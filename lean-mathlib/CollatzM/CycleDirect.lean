import Mathlib
import CollatzM.CycleExpBound
import CollatzM.RhinAxiom

/-!
# Satz 92: Direkte Minimum-Schranke für echte Collatz-Zyklen

Satz 91 (`Collatz.cycle_product_bound`, elementar in `lean/`) zeigt für jeden Zyklus
`T^p(n) = n` mit Minimum `μ = n` und `O` ungeraden Gliedern

  `2^p · μ^O ≤ (3μ+1)^O`,

und `Collatz.cycle_three_pow_lt` liefert `3^O < 2^p`. Hier folgt daraus:

* `p·log 2 − O·log 3 ≤ O / (3μ)`  (obere Schranke für die Linearform),
* **axiomfrei:** `3μ ≤ O · (3^O + 1)` (mit Satz 90, `lin_form_lower`),
* **bedingt auf das Rhin-Axiom:** `3μ < O · e^{13.3 (0.46057 + log O)}`.

Gegenüber Satz 88–90 braucht diese Version keine Block-Zerlegung und ist um den
Faktor 3 schärfer.
-/

namespace CollatzM

open Real

theorem cycle_lin_upper (O p μ : ℕ) (hμ : 1 ≤ μ) (h : 2 ^ p * μ ^ O ≤ (3 * μ + 1) ^ O) :
    (p : ℝ) * Real.log 2 - O * Real.log 3 ≤ (O : ℝ) / (3 * μ) := by
  have hμr : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hr : ((2 : ℝ) ^ p * (μ : ℝ) ^ O) ≤ (3 * (μ : ℝ) + 1) ^ O := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hl
  have h3 : Real.log (3 * (μ : ℝ)) = Real.log 3 + Real.log μ :=
    Real.log_mul (by norm_num) hμr.ne'
  have hq : Real.log (3 * (μ : ℝ) + 1) - Real.log (3 * μ) ≤ 1 / (3 * μ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (3 * (μ : ℝ) + 1) / (3 * μ) by positivity)
    have e : (3 * (μ : ℝ) + 1) / (3 * μ) - 1 = 1 / (3 * μ) := by field_simp; ring
    linarith
  have hO : (0 : ℝ) ≤ O := by positivity
  have step : (O : ℝ) * (Real.log (3 * (μ : ℝ) + 1) - Real.log (3 * μ)) ≤ (O : ℝ) / (3 * μ) := by
    calc (O : ℝ) * (Real.log (3 * (μ : ℝ) + 1) - Real.log (3 * μ))
        ≤ (O : ℝ) * (1 / (3 * μ)) := mul_le_mul_of_nonneg_left hq hO
      _ = (O : ℝ) / (3 * μ) := by ring
  nlinarith

/-- Satz 92a (axiomfrei): `3μ ≤ O·(3^O+1)` für das Minimum `μ` eines Zyklus. -/
theorem cycle_min_direct (O p μ : ℕ) (hμ : 1 ≤ μ) (hpos : 3 ^ O < 2 ^ p)
    (h : 2 ^ p * μ ^ O ≤ (3 * μ + 1) ^ O) :
    3 * (μ : ℝ) ≤ O * ((3 : ℝ) ^ O + 1) := by
  have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hμr : (0 : ℝ) < 3 * μ := by linarith
  have u := cycle_lin_upper O p μ hμ h
  have l := lin_form_lower O p hpos
  have hc : 1 / ((3 : ℝ) ^ O + 1) ≤ (O : ℝ) / (3 * μ) := le_trans l u
  have hb : (0 : ℝ) < (3 : ℝ) ^ O + 1 := by positivity
  rw [div_le_div_iff₀ hb hμr] at hc
  linarith

/-- Satz 92b (BEDINGT auf `rhin_simons_de_weger`): `3μ < O·e^{13.3(0.46057+log O)}`. -/
theorem cycle_min_direct_rhin (O p μ : ℕ) (hO : 1 ≤ O) (hμ : 1 ≤ μ) (hpos : 3 ^ O < 2 ^ p)
    (h : 2 ^ p * μ ^ O ≤ (3 * μ + 1) ^ O) :
    3 * (μ : ℝ) < O * Real.exp ((133 / 10 : ℝ) * (46057 / 100000 + Real.log O)) := by
  have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hμr : (0 : ℝ) < 3 * μ := by linarith
  have r := rhin_simons_de_weger O p hO hpos
  have u := cycle_lin_upper O p μ hμ h
  set X : ℝ := (133 / 10 : ℝ) * (46057 / 100000 + Real.log O) with hX
  have hneg : -(133 / 10 : ℝ) * (46057 / 100000 + Real.log O) = -X := by rw [hX]; ring
  rw [hneg, Real.exp_neg] at r
  have hc : (Real.exp X)⁻¹ < (O : ℝ) / (3 * μ) := lt_of_lt_of_le r u
  have he : 0 < Real.exp X := Real.exp_pos X
  rw [inv_lt_iff_one_lt_mul₀ he, div_mul_eq_mul_div, one_lt_div hμr] at hc
  linarith [mul_comm (O : ℝ) (Real.exp X)]

end CollatzM
