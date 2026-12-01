import Collatz.MinPrefix

/-!
# Satz 123: Scharfe Schranke für Zyklenglieder

Ist `x` Glied eines Zyklus der Länge `p` mit `O` ungeraden Schritten und
`2^p = 3^O + d`, so gilt
`d · x + 2^p ≤ 3^O · 2^(p-O)`.
Für `d ≥ 1` folgt `x < 3^O · 2^(p-O) / (2^p - 3^O)`, die klassische
Böhm–Sontacchi-artige Schranke.
-/

namespace Collatz

theorem cycle_sharp_bound {x p d : Nat} (hc : Titer p x = x)
    (hd : 3 ^ oddsT p x + d = 2 ^ p) :
    d * x + 2 ^ p ≤ 3 ^ oddsT p x * 2 ^ (p - oddsT p x) := by
  have h := affine_upper p x
  rw [hc, ← hd] at h
  rw [← hd]
  generalize 3 ^ oddsT p x = A at h ⊢
  generalize 2 ^ (p - oddsT p x) = B at h ⊢
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, Nat.mul_add] at h
  -- h : A * x + A + (d * x + d) ≤ A * x + A * B
  have h2 : A + (d * x + d) ≤ A * B := by
    rw [Nat.add_assoc] at h
    exact Nat.le_of_add_le_add_left h
  generalize A * B = C at h2 ⊢
  generalize d * x = E at h2 ⊢
  omega

end Collatz
