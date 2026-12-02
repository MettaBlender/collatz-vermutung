import Collatz.MaxResidueCriterion

/-!
# Satz 134: Quantitative Restklassen-Schranken für Bahnminima und -maxima

Verschärfung von Satz 132/133. Sei `r` ein Rest modulo `2^k`, `o = oddsT k r` und
`a = ⌊x / 2^k⌋`, also `x = r + 2^k·a`. Aus `T^k(r + 2^k·a) = T^k(r) + 3^o·a` folgt:

* Ist `3^o ≤ 2^k` und `m ≡ r (mod 2^k)` ein Bahnminimum (`m ≤ T^j(m)` für alle `j`), so gilt
  `r + (2^k − 3^o)·a ≤ T^k(r)` — in einer **kontrahierenden** Klasse (`3^o < 2^k`) ist der
  „Höhenparameter“ `a` also durch `T^k(r) − r` beschränkt: nur endlich viele Bahnminima.
* Ist `2^k ≤ 3^o` und `M ≡ r (mod 2^k)` ein Bahnmaximum, so gilt `T^k(r) + (3^o − 2^k)·a ≤ r` — in einer
  **expandierenden** Klasse (`2^k < 3^o`) gibt es nur endlich viele Bahnmaxima.

Satz 132/133 sind die Spezialfälle `T^k(r) < r` bzw. `r < T^k(r)` (dann gibt es gar keine).

Korollar: Ein Bahnminimum `m ≡ 1 (mod 4)` ist `m = 1`
(`1 → 2 → 1`, `3 < 4`, also `(4 − 3)·a ≤ 0`).
-/

namespace Collatz

theorem min_residue_bound {m k r : Nat} (hr : m % 2 ^ k = r)
    (h3 : 3 ^ oddsT k r ≤ 2 ^ k) (hmin : ∀ j, m ≤ Titer j m) :
    r + (2 ^ k - 3 ^ oddsT k r) * (m / 2 ^ k) ≤ Titer k r := by
  have hm : m = r + 2 ^ k * (m / 2 ^ k) := by rw [← hr]; exact (Nat.mod_add_div m (2 ^ k)).symm
  generalize m / 2 ^ k = a at hm ⊢
  have hk := hmin k
  rw [hm, (affine k r a).1] at hk
  rw [Nat.sub_mul]
  have : 3 ^ oddsT k r * a ≤ 2 ^ k * a := Nat.mul_le_mul_right a h3
  omega

theorem max_residue_bound {M k r : Nat} (hr : M % 2 ^ k = r)
    (h3 : 2 ^ k ≤ 3 ^ oddsT k r) (hmax : ∀ j, Titer j M ≤ M) :
    Titer k r + (3 ^ oddsT k r - 2 ^ k) * (M / 2 ^ k) ≤ r := by
  have hm : M = r + 2 ^ k * (M / 2 ^ k) := by rw [← hr]; exact (Nat.mod_add_div M (2 ^ k)).symm
  generalize M / 2 ^ k = a at hm ⊢
  have hk := hmax k
  rw [hm, (affine k r a).1] at hk
  rw [Nat.sub_mul]
  have : 2 ^ k * a ≤ 3 ^ oddsT k r * a := Nat.mul_le_mul_right a h3
  omega

/-- In einer kontrahierenden Klasse ist ein Bahnminimum explizit beschränkt. -/
theorem min_bounded_in_contracting_class {m k r : Nat} (hr : m % 2 ^ k = r)
    (h3 : 3 ^ oddsT k r < 2 ^ k) (hmin : ∀ j, m ≤ Titer j m) :
    m / 2 ^ k ≤ Titer k r - r := by
  have hb := min_residue_bound hr (Nat.le_of_lt h3) hmin
  have : m / 2 ^ k ≤ (2 ^ k - 3 ^ oddsT k r) * (m / 2 ^ k) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Ein Bahnminimum `m ≡ 1 (mod 4)` ist die `1`. -/
theorem min_one_mod_four {m : Nat} (h : m % 4 = 1) (hmin : ∀ j, m ≤ Titer j m) : m = 1 := by
  have hb := min_bounded_in_contracting_class (k := 2) (r := 1) h (by decide) hmin
  have h1 : Titer 2 1 = 1 := by decide
  rw [h1] at hb
  omega

end Collatz
