import Collatz.MinResidueCriterion

/-!
# Satz 133: Das duale Restklassen-Kriterium für Bahnmaxima

Spiegelbild von Satz 132. Sei `r` ein Rest modulo `2^k` mit `o = oddsT k r`. Gilt
* `2^k ≤ 3^o` (der Koeffizient wächst) und
* `r < T^k(r)` (der Rest selbst steigt),

so ist **keine** Zahl `M ≡ r (mod 2^k)` ein Bahnmaximum (`T^j(M) ≤ M` für alle `j`), also auch
kein Zyklenmaximum. Beweis: `T^k(r + 2^k·a) = T^k(r) + 3^o·a > r + 2^k·a`.

Korollare (endliche Prüfung an je einem Vertreter, gültig für unendlich viele Zahlen):
* `r = 1 (mod 2)`: `T(1) = 2 > 1`, also ist ein Zyklenmaximum gerade;
* `r = 3 (mod 4)`: `T²(3) = 8 > 3`;
* `r = 6 (mod 8)`: `6 → 3 → 5 → 8`, `3² = 9 ≥ 8`, also `M ≢ 6 (mod 8)`.
-/

namespace Collatz

theorem max_residue_criterion {M k r : Nat} (hr : M % 2 ^ k = r)
    (h3 : 2 ^ k ≤ 3 ^ oddsT k r) (hrise : r < Titer k r)
    (hmax : ∀ j, Titer j M ≤ M) : False := by
  have hm : M = r + 2 ^ k * (M / 2 ^ k) := by rw [← hr]; exact (Nat.mod_add_div M (2 ^ k)).symm
  have hk := hmax k
  rw [hm, (affine k r (M / 2 ^ k)).1] at hk
  generalize M / 2 ^ k = a at hk
  have : 2 ^ k * a ≤ 3 ^ oddsT k r * a := Nat.mul_le_mul_right a h3
  omega

/-- Ein Bahnmaximum ist gerade und nicht ≡ 6 (mod 8). -/
theorem max_even_not_6_mod_8 {M : Nat} (hmax : ∀ j, Titer j M ≤ M) :
    M % 2 = 0 ∧ M % 8 ≠ 6 := by
  constructor
  · by_cases h : M % 2 = 1
    · exact (max_residue_criterion (k := 1) (r := 1) h (by decide) (by decide) hmax).elim
    · omega
  · intro h
    exact max_residue_criterion (k := 3) (r := 6) h (by decide) (by decide) hmax

end Collatz
