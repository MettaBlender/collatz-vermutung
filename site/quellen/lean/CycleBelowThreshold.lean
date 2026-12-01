import Collatz.SignDetermined
import Collatz.WindowDichotomy

/-!
# Satz 122: Zyklenglieder liegen unter der Paritätsschwelle

Ist `x ≥ 1` ein Glied eines Zyklus der Länge `p ≥ 1` mit `O` ungeraden Schritten,
so gilt `x < 3^O · 2^(p-O)`.  Grund: Ab dieser Schwelle bestimmt der
Paritätsvektor das Vorzeichen (Satz 121), und `3^O = 2^p` ist aus
Paritätsgründen unmöglich.
-/

namespace Collatz

private theorem cbt_three_pow_odd : ∀ n : Nat, 3 ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, Nat.mul_mod, cbt_three_pow_odd n]

private theorem cbt_two_pow_even {p : Nat} (hp : 1 ≤ p) : 2 ^ p % 2 = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [Nat.pow_succ, Nat.mul_mod_left]

theorem three_pow_ne_two_pow {O p : Nat} (hp : 1 ≤ p) : 3 ^ O ≠ 2 ^ p := by
  intro h
  have h1 := cbt_three_pow_odd O
  rw [h, cbt_two_pow_even hp] at h1
  exact absurd h1 (by decide)

theorem cycle_below_threshold {x p : Nat} (hx : 1 ≤ x) (hp : 1 ≤ p)
    (hc : Titer p x = x) :
    x < 3 ^ oddsT p x * 2 ^ (p - oddsT p x) := by
  rcases Nat.lt_or_ge x (3 ^ oddsT p x * 2 ^ (p - oddsT p x)) with hlt | hge
  · exact hlt
  · have hle : 3 ^ oddsT p x ≤ 2 ^ p :=
      falling_window (by rw [hc]; exact hx) (Nat.le_of_eq hc)
    have hlt : 3 ^ oddsT p x < 2 ^ p :=
      Nat.lt_of_le_of_ne hle (three_pow_ne_two_pow hp)
    have h := large_descent hlt hge
    rw [hc] at h
    exact absurd h (Nat.lt_irrefl _)

end Collatz
