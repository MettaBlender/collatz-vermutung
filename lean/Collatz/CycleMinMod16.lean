import Collatz.CoeffStopping

/-!
# Satz 128: Das Minimum eines nichttrivialen Zyklus ist ≡ 3 (mod 4) und ≢ 3 (mod 16)

Ist `m ≥ 2` das kleinste Glied seiner Bahn (insbesondere das Minimum eines Zyklus), so kann `m` nicht ≡ 1 (mod 4) sein
(sonst wäre `T²(m) = (3m+1)/4 < m`) und auch nicht ≡ 3 (mod 16)
(sonst wäre `T⁴(m) = (9m+5)/16 < m`). Zusammen mit der Ungeradheit des Minimums
bleibt `m ≡ 7, 11, 15 (mod 16)`.
-/

namespace Collatz

private theorem cmm_T_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T; rw [if_pos h]

private theorem cmm_T_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; rw [if_neg (by omega)]

theorem cycle_min_mod16 {m : Nat} (hm : 2 ≤ m) (hmin : ∀ j, m ≤ Titer j m) :
    m % 4 = 3 ∧ m % 16 ≠ 3 := by
  -- m ist ungerade, sonst wäre T(m) = m/2 < m.
  have hodd : m % 2 = 1 := by
    have h1 : m ≤ T m := hmin 1
    by_cases h : m % 2 = 0
    · rw [cmm_T_even h] at h1; omega
    · omega
  have h2 : m ≤ T (T m) := hmin 2
  have h4 : m ≤ T (T (T (T m))) := hmin 4
  rw [cmm_T_odd hodd] at h2 h4
  constructor
  · by_cases h1 : m % 4 = 1
    · rw [cmm_T_even (by omega)] at h2; omega
    · omega
  · intro h3
    have e1 : (3 * m + 1) / 2 % 2 = 1 := by omega
    rw [cmm_T_odd e1] at h4
    have e2 : (3 * ((3 * m + 1) / 2) + 1) / 2 % 2 = 0 := by omega
    rw [cmm_T_even e2] at h4
    have e3 : (3 * ((3 * m + 1) / 2) + 1) / 2 / 2 % 2 = 0 := by omega
    rw [cmm_T_even e3] at h4
    omega

end Collatz
