import Collatz.CycleWindow

/-!
# Satz 112: Präfix-Bedingung am Bahnmaximum

Ist `n ≥ 1` das Maximum seiner eigenen Vorwärtsbahn (`T^j n ≤ n` für alle `j`, z. B. das
grösste Glied eines Zyklus), dann gilt für **jede** Fensterlänge `w`

  `3^(oddsT w n) ≤ 2^w`,

d. h. jedes Anfangsstück der Paritätsfolge ab dem Maximum hat höchstens `w · log₃ 2 ≈ 0.63 w`
ungerade Schritte. Insbesondere ist der erste Schritt ab dem Maximum gerade (`w = 1`), und
von zwei Schritten ist höchstens einer ungerade.

Beweis: Satz 101 (Fensterwachstum) `3^o · n ≤ 2^w · T^w n ≤ 2^w · n`, dann durch `n` kürzen.
Das ist die Umkehrung der Terras-Bedingung: Terras-Zahlen fallen unter ihren Start, das
Maximum darf nie darüber steigen. Ehrlich: eine notwendige Bedingung, kein Ausschluss.
-/

namespace Collatz

/-- **Satz 112.** Präfix-Bedingung für ein Bahnmaximum. -/
theorem max_prefix {n : Nat} (hn : 1 ≤ n) (hmax : ∀ j, Titer j n ≤ n) (w : Nat) :
    3 ^ oddsT w n ≤ 2 ^ w := by
  have hg := window_growth w n
  have h2 : 2 ^ w * Titer w n ≤ 2 ^ w * n := Nat.mul_le_mul_left _ (hmax w)
  have h3 : 3 ^ oddsT w n * n ≤ 2 ^ w * n := Nat.le_trans hg h2
  exact Nat.le_of_mul_le_mul_right h3 hn

/-- Folgerung: der erste Schritt ab einem Bahnmaximum ist gerade. -/
theorem max_first_even {n : Nat} (hn : 1 ≤ n) (hmax : ∀ j, Titer j n ≤ n) :
    n % 2 = 0 := by
  have h := max_prefix hn hmax 1
  have e : oddsT 1 n = (if n % 2 = 1 then 1 else 0) + oddsT 0 (T n) := rfl
  rw [e] at h
  by_cases hp : n % 2 = 1
  · rw [if_pos hp] at h
    have e0 : oddsT 0 (T n) = 0 := rfl
    rw [e0] at h
    exact absurd h (by decide)
  · omega

end Collatz
