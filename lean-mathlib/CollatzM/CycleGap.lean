import Mathlib

/-!
# Satz 88: Das Zyklus-Minimum ist durch den Abstand zu log₂ 3 beschränkt

Für einen k-Block-Zyklus mit Minimum `μ`, `O` ungeraden und `L` Schritten gilt nach
Satz 77b (`block_min_bound`) die Ungleichung `2^L · μ^k < 3^O · (μ+1)^k`, und `k ≤ O`
(jeder Block hat mindestens einen Aufstiegsschritt). Daraus folgt hier

  `L · log 2 − O · log 3 < O / μ`,   also   `(L/O − log₂ 3) · log 2 < 1/μ`.

Zusammen mit Satz 87 (`L/O > log₂ 3`): Der Abstand `δ = L/O − log₂ 3` ist positiv,
und das Minimum erfüllt `μ < 1 / (δ · log 2)`. Ein Zyklus mit grossem Minimum muss
also ein Verhältnis `L/O` haben, das extrem nahe an `log₂ 3` liegt. Wie nahe
rationale Zahlen `L/O` an `log₂ 3` herankommen können, ist genau die Frage, die
Kettenbrüche und (quantitativ) Bakers Satz beantworten.
-/

namespace CollatzM

open Real

theorem cycle_gap (O L k μ : ℕ) (hk : k ≤ O) (hμ : 1 ≤ μ)
    (h : 2 ^ L * μ ^ k < 3 ^ O * (μ + 1) ^ k) :
    (L : ℝ) * Real.log 2 - O * Real.log 3 < (O : ℝ) / μ := by
  have hμr : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hr : ((2 : ℝ) ^ L * (μ : ℝ) ^ k) < (3 : ℝ) ^ O * ((μ : ℝ) + 1) ^ k := by
    exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  -- log(μ+1) − log μ = log(1 + 1/μ) ≤ 1/μ
  have hq : Real.log ((μ : ℝ) + 1) - Real.log μ ≤ 1 / μ := by
    rw [← Real.log_div (by positivity) hμr.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((μ : ℝ) + 1) / μ by positivity)
    have e : ((μ : ℝ) + 1) / μ - 1 = 1 / μ := by field_simp; ring
    linarith
  have hq0 : 0 ≤ Real.log ((μ : ℝ) + 1) - Real.log μ := by
    have := Real.log_le_log hμr (by linarith : (μ : ℝ) ≤ μ + 1)
    linarith
  have hkO : (k : ℝ) ≤ O := by exact_mod_cast hk
  have step : (k : ℝ) * (Real.log ((μ : ℝ) + 1) - Real.log μ) ≤ (O : ℝ) / μ := by
    calc (k : ℝ) * (Real.log ((μ : ℝ) + 1) - Real.log μ)
        ≤ (O : ℝ) * (Real.log ((μ : ℝ) + 1) - Real.log μ) :=
          mul_le_mul_of_nonneg_right hkO hq0
      _ ≤ (O : ℝ) * (1 / μ) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (O : ℝ) / μ := by ring
  nlinarith

theorem cycle_gap_ratio (O L k μ : ℕ) (hO : 1 ≤ O) (hk : k ≤ O) (hμ : 1 ≤ μ)
    (h : 2 ^ L * μ ^ k < 3 ^ O * (μ + 1) ^ k) :
    ((L : ℝ) / O - Real.logb 2 3) * Real.log 2 < 1 / μ := by
  have hO' : (0 : ℝ) < O := by exact_mod_cast hO
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have g := cycle_gap O L k μ hk hμ h
  have e : ((L : ℝ) / O - Real.logb 2 3) * Real.log 2
      = ((L : ℝ) * Real.log 2 - O * Real.log 3) / O := by
    rw [Real.logb]; field_simp
  rw [e, div_lt_iff₀ hO']
  have : (1 : ℝ) / μ * O = (O : ℝ) / μ := by ring
  linarith

end CollatzM
