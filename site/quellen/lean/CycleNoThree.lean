import Collatz.DenseTree
import Collatz.CycleRatio
import Collatz.MinPrefix

/-!
# Satz 125: Kein Zyklenglied ist durch 3 teilbar

Ein positiver Zyklus der Länge `p ≥ 1` enthält mindestens einen ungeraden
Schritt (sonst wäre `T^p x = x / 2^p < x`). Nach einem ungeraden Schritt ist
ein Wert nie durch 3 teilbar, und gerade Schritte erhalten diese Eigenschaft.
Weil jedes Zyklenglied selbst Startpunkt desselben Zyklus ist, ist **kein**
Glied ein Vielfaches von 3.
-/

namespace Collatz

/-- Ein positiver Zyklus hat mindestens einen ungeraden Schritt. -/
theorem cycle_odds_pos {x p : Nat} (hx : 1 ≤ x) (hp : 1 ≤ p) (hc : Titer p x = x) :
    1 ≤ oddsT p x := by
  rcases Nat.lt_or_ge (oddsT p x) 1 with h | h
  · exfalso
    have h0 : oddsT p x = 0 := by omega
    have hu := affine_upper p x
    rw [hc, h0, Nat.pow_zero, Nat.one_mul, Nat.sub_zero] at hu
    have h2 : 2 ≤ 2 ^ p := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hp
      simpa using this
    rw [Nat.mul_add, Nat.mul_one] at hu
    generalize 2 ^ p = B at hu h2
    have : 2 * x ≤ B * x := Nat.mul_le_mul_right x h2
    omega
  · exact h

theorem cycle_no_multiple_of_three {x p : Nat} (hx : 1 ≤ x) (hp : 1 ≤ p)
    (hc : Titer p x = x) (j : Nat) : Titer j x % 3 ≠ 0 := by
  obtain ⟨hcj, hoj⟩ := cycle_rot hc j
  have hO : 1 ≤ oddsT p (Titer j x) := by rw [hoj]; exact cycle_odds_pos hx hp hc
  have := Titer_mod_three p (Titer j x) hO
  rw [hcj] at this
  exact this

end Collatz
