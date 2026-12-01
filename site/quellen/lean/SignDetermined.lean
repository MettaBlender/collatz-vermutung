import Collatz.EventualDescent
import Collatz.CycleWindow

/-!
# Satz 121: Der Paritätsvektor bestimmt das Vorzeichen

Für jeden Startwert `x` gilt: sinkt das Fenster (`T^w x < x`), so ist es
kontrahierend (`3^o < 2^w`).  Ab `x ≥ 3^o · 2^(w-o)` gilt auch die Umkehrung.
Für grosse `x` hängt also, ob ein Fenster sinkt, nur noch vom Paritätsvektor ab.
-/

namespace Collatz

theorem descent_contracting {w x : Nat} (h : Titer w x < x) :
    3 ^ oddsT w x < 2 ^ w := by
  have hg := window_growth w x
  have hp : 0 < 2 ^ w := Nat.pow_pos (by decide : 0 < 2)
  have h2 : 2 ^ w * Titer w x < 2 ^ w * x := Nat.mul_lt_mul_of_pos_left h hp
  have h3 : 3 ^ oddsT w x * x < 2 ^ w * x := Nat.lt_of_le_of_lt hg h2
  rcases Nat.lt_or_ge (3 ^ oddsT w x) (2 ^ w) with hlt | hge
  · exact hlt
  · exact absurd (Nat.lt_of_lt_of_le h3 (Nat.mul_le_mul_right x hge)) (Nat.lt_irrefl _)

theorem sign_determined {w x : Nat} (hx : 3 ^ oddsT w x * 2 ^ (w - oddsT w x) ≤ x) :
    Titer w x < x ↔ 3 ^ oddsT w x < 2 ^ w := by
  exact ⟨descent_contracting, fun hc => large_descent hc hx⟩

end Collatz
