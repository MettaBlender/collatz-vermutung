import Collatz.DescentThreshold

/-!
# Satz 120: Explizite Absinkgarantie fuer kontrahierende Fenster

Ist ein Fenster der Laenge `w` mit `o` ungeraden Schritten kontrahierend
(`3^o < 2^w`), so sinkt jeder Startwert `x ≥ 3^o · 2^(w-o)` nach `w`
Schritten strikt unter `x`.  Allgemeiner reicht `3^o · 2^(w-o) ≤ d · x`
mit `3^o + d = 2^w`.
-/

namespace Collatz

theorem eventual_descent {w x d : Nat} (hd : 3 ^ oddsT w x + d = 2 ^ w)
    (hx : 3 ^ oddsT w x * 2 ^ (w - oddsT w x) ≤ d * x) :
    Titer w x < x := by
  apply descent_threshold
  rw [← hd, Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_left hx _

theorem large_descent {w x : Nat} (hc : 3 ^ oddsT w x < 2 ^ w)
    (hx : 3 ^ oddsT w x * 2 ^ (w - oddsT w x) ≤ x) :
    Titer w x < x := by
  have hd : 3 ^ oddsT w x + (2 ^ w - 3 ^ oddsT w x) = 2 ^ w :=
    Nat.add_sub_of_le (Nat.le_of_lt hc)
  apply eventual_descent hd
  have h1 : 1 ≤ 2 ^ w - 3 ^ oddsT w x := Nat.sub_pos_of_lt hc
  calc 3 ^ oddsT w x * 2 ^ (w - oddsT w x) ≤ x := hx
    _ = 1 * x := (Nat.one_mul x).symm
    _ ≤ (2 ^ w - 3 ^ oddsT w x) * x := Nat.mul_le_mul_right _ h1

end Collatz
