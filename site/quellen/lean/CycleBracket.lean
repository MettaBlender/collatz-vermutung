import Collatz.CycleSharpBound
import Collatz.CycleSandwich
import Collatz.CycleRatio

/-!
# Satz 124: Zweiseitige Zyklenklammer

Für einen Zyklus der Länge `p` mit `O` ungeraden Schritten und Defekt
`d = 2^p − 3^O` liegt **jedes** Zyklenglied `x_j` in der Klammer

  `3^O − 2^O ≤ d · x_j`  und  `d · x_j + 2^p ≤ 3^O · 2^(p−O)`.

Die untere Schranke kommt aus der unteren Sandwich-Ungleichung,
die obere aus der scharfen Zyklenschranke (Satz 123), beide über die
Rotationsinvarianz auf jedes Glied übertragen.
-/

namespace Collatz

theorem cycle_bracket {x p d : Nat} (hc : Titer p x = x)
    (hd : 3 ^ oddsT p x + d = 2 ^ p) (j : Nat) :
    3 ^ oddsT p x ≤ d * Titer j x + 2 ^ oddsT p x ∧
      d * Titer j x + 2 ^ p ≤ 3 ^ oddsT p x * 2 ^ (p - oddsT p x) := by
  obtain ⟨hcj, hoj⟩ := cycle_rot hc j
  have hdj : 3 ^ oddsT p (Titer j x) + d = 2 ^ p := by rw [hoj]; exact hd
  have hup := cycle_sharp_bound hcj hdj
  rw [hoj] at hup
  refine ⟨?_, hup⟩
  have hlo := cycle_lower_sandwich hcj
  rw [hoj, ← hd] at hlo
  generalize 3 ^ oddsT p x = A at hlo ⊢
  generalize 2 ^ oddsT p x = B at hlo ⊢
  generalize Titer j x = y at hlo ⊢
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at hlo
  generalize A * y = C at hlo ⊢
  generalize d * y = E at hlo ⊢
  omega

end Collatz
