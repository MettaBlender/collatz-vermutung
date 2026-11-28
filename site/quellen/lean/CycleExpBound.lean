import Mathlib
import CollatzM.CycleGap

/-!
# Satz 90 (axiomfrei): Exponentielle Schranke für das Zyklus-Minimum

Gegenstück zu Satz 89 ohne jedes Zusatzaxiom. Aus `3^O < 2^L` folgt elementar
`2^L ≥ 3^O + 1`, also

  `L·log 2 − O·log 3 = log(2^L / 3^O) ≥ log(1 + 3^{−O}) ≥ 1/(3^O + 1)`.

Mit Satz 88 (`L·log 2 − O·log 3 < O/μ`) folgt für jeden k-Block-Zyklus

  `μ < O · (3^O + 1)`.

Ein Zyklus mit `O` ungeraden Schritten hat also ein Minimum unterhalb einer expliziten
Schranke, die nur von `O` abhängt. Rhins Schranke (Satz 89, bedingt) verbessert das
von exponentiell auf polynomial in `O`.
-/

namespace CollatzM

open Real

theorem lin_form_lower (O L : ℕ) (hpos : 3 ^ O < 2 ^ L) :
    1 / ((3 : ℝ) ^ O + 1) ≤ (L : ℝ) * Real.log 2 - O * Real.log 3 := by
  have h1 : 3 ^ O + 1 ≤ 2 ^ L := hpos
  have hr : (3 : ℝ) ^ O + 1 ≤ (2 : ℝ) ^ L := by exact_mod_cast h1
  have ha : (0 : ℝ) < 3 ^ O := by positivity
  have e : (L : ℝ) * Real.log 2 - O * Real.log 3 = Real.log ((2 : ℝ) ^ L / 3 ^ O) := by
    rw [Real.log_div (by positivity) ha.ne', Real.log_pow, Real.log_pow]
  rw [e]
  have hx : (0 : ℝ) < ((3 : ℝ) ^ O + 1) / 3 ^ O := by positivity
  have hl := Real.one_sub_inv_le_log_of_pos hx
  have hm : Real.log (((3 : ℝ) ^ O + 1) / 3 ^ O) ≤ Real.log ((2 : ℝ) ^ L / 3 ^ O) :=
    Real.log_le_log hx (div_le_div_of_nonneg_right hr ha.le)
  have hi : 1 - (((3 : ℝ) ^ O + 1) / 3 ^ O)⁻¹ = 1 / ((3 : ℝ) ^ O + 1) := by
    field_simp; ring
  linarith

/-- Satz 90 (axiomfrei): Minimum eines k-Block-Zyklus `μ < O · (3^O + 1)`. -/
theorem cycle_min_exp (O L k μ : ℕ) (hk : k ≤ O) (hμ : 1 ≤ μ)
    (hpos : 3 ^ O < 2 ^ L) (h : 2 ^ L * μ ^ k < 3 ^ O * (μ + 1) ^ k) :
    (μ : ℝ) < O * ((3 : ℝ) ^ O + 1) := by
  have hμr : (0 : ℝ) < μ := by exact_mod_cast hμ
  have g := cycle_gap O L k μ hk hμ h
  have l := lin_form_lower O L hpos
  have hc : 1 / ((3 : ℝ) ^ O + 1) < (O : ℝ) / μ := lt_of_le_of_lt l g
  have hb : (0 : ℝ) < (3 : ℝ) ^ O + 1 := by positivity
  rw [div_lt_div_iff₀ hb hμr] at hc
  linarith

end CollatzM
