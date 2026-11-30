import Collatz.MinPrefix

/-!
# Satz 119: Explizite Absinkschwelle

Für jedes `x` und jede Fensterlänge `w` mit `o` ungeraden und `e = w − o` geraden Schritten
gilt das Fenster-Sandwich

  `3^o · x ≤ 2^w · T^w(x)`  (Satz 101)  und  `2^w · T^w(x) < 3^o · (x + 2^e)`  (Satz 113).

Daraus folgt eine **explizite** Absinkschwelle: Ist `3^o · (x + 2^e) ≤ 2^w · x`, so ist
`T^w(x) < x`. Hängt der Paritätsvektor nur von `x mod 2^w` ab (Terras), heisst das: Ist
`3^o < 2^w`, dann sinkt jedes `x` dieser Restklasse ab, sobald
`x ≥ 3^o · 2^e / (2^w − 3^o)`. Die Schranke ist ganz allgemein und rein strukturell.
Ehrlich: sie erfasst nur Klassen mit `3^o < 2^w`, die Ausnahmeklassen bleiben offen.
-/

namespace Collatz

/-- **Satz 119a.** Oberer Teil des Fenster-Sandwichs, strikt. -/
theorem window_upper_strict (w x : Nat) :
    2 ^ w * Titer w x < 3 ^ oddsT w x * (x + 2 ^ (w - oddsT w x)) := by
  have h := affine_upper w x
  have hp : 0 < 2 ^ w := Nat.pow_pos (by decide : 0 < 2)
  have : 2 ^ w * Titer w x < 2 ^ w * (Titer w x + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp
  exact Nat.lt_of_lt_of_le this h

/-- **Satz 119b.** Explizite Absinkschwelle. -/
theorem descent_threshold {w x : Nat}
    (h : 3 ^ oddsT w x * (x + 2 ^ (w - oddsT w x)) ≤ 2 ^ w * x) :
    Titer w x < x := by
  have h1 := Nat.lt_of_lt_of_le (window_upper_strict w x) h
  rcases Nat.lt_or_ge (Titer w x) x with hlt | hge
  · exact hlt
  · exact absurd (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hge)) (Nat.lt_irrefl _)

end Collatz
