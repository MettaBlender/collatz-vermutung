import Collatz.CoeffStopping
import Collatz.CycleUpper
import Collatz.ExtremeBounds

/-!
# Satz 135: Das Prinzip des kleinsten Vertreters (und seine diophantische Grenze)

Sei `o = oddsT k n` und `3^o < 2^k` (kontrahierendes Fenster). Satz 120 garantiert den Abstieg
`T^k(n) < n` erst ab `n ≥ 3^o · 2^(k−o)`. Hier die scharfe Version: Gilt die diophantische
Bedingung

  `3^o − 2^o < (2^k − 3^o) · 2^o`,

so fällt **schon jedes `n ≥ 2^k`**. In einer solchen Restklasse modulo `2^k` kann also höchstens
der kleinste Vertreter `r < 2^k` ein Bahnminimum sein.

Beweis: Die scharfe Koeffizientenschranke (Satz 94, `cT_upper`)
`cT · 2^o + 2^k · 2^o ≤ 2^k · 3^o` gibt `cT · 2^o ≤ 2^k · (3^o − 2^o) < (2^k − 3^o) · 2^k · 2^o`,
also `cT < (2^k − 3^o) · n`, und das ist genau das Abstiegskriterium.

Die Bedingung gilt immer, wenn `2 · 3^o ≤ 2^k` (stark kontrahierend). Schwierig sind nur
Fenster mit `3^o` knapp unter `2^k`: Dort entscheidet die Grösse von `2^k − 3^o`, also eine
Frage vom Typ Baker (lineare Formen in Logarithmen), die hier ehrlich offen bleibt.
Die Schranke ist scharf, denn `cT_upper` wird vom Paritätsmuster „alle ungeraden Schritte am
Ende“ angenommen. Bis `k = 18` hat jede kontrahierende Restklasse das Prinzip erfüllt (Rechnung,
kein Beweis).
-/

namespace Collatz

private theorem sr_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  apply Nat.lt_of_not_le
  intro hba
  have := Nat.mul_le_mul_right c hba
  omega

private theorem sr_descent_of_coeff {n j : Nat} (h3 : 3 ^ oddsT j n < 2 ^ j)
    (hc : cT j n < (2 ^ j - 3 ^ oddsT j n) * n) : Titer j n < n := by
  have f := Titer_formula j n
  rw [Nat.sub_mul] at hc
  have hle : 3 ^ oddsT j n * n ≤ 2 ^ j * n := Nat.mul_le_mul_right n (Nat.le_of_lt h3)
  have : Titer j n * 2 ^ j < n * 2 ^ j := by
    rw [Nat.mul_comm (Titer j n), Nat.mul_comm n]; omega
  exact sr_lt_of_mul_lt_mul_right this

theorem smallest_rep_descent {k n : Nat} (h3 : 3 ^ oddsT k n < 2 ^ k)
    (hD : 3 ^ oddsT k n < (2 ^ k - 3 ^ oddsT k n + 1) * 2 ^ oddsT k n)
    (hn : 2 ^ k ≤ n) : Titer k n < n := by
  apply sr_descent_of_coeff h3
  have hu := cT_upper k n
  generalize hA : 3 ^ oddsT k n = A at *
  generalize hB : 2 ^ oddsT k n = B at *
  generalize hK : 2 ^ k = K at *
  generalize cT k n = c at *
  have hD' : A + B ≤ (K - A) * B + B + B := by
    rw [Nat.add_mul, Nat.one_mul] at hD; omega
  -- c·B ≤ K·(A − B) < (K − A)·K·B ≤ (K − A)·n·B
  have h1 : c * B + K * B ≤ K * A := hu
  have h2 : K * A < K * ((K - A) * B + B) := by
    apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hD; omega
  have h3' : c * B < K * ((K - A) * B) := by
    rw [Nat.mul_add] at h2; omega
  have h4 : K * ((K - A) * B) ≤ ((K - A) * n) * B := by
    rw [← Nat.mul_assoc, Nat.mul_comm K (K - A)]
    exact Nat.mul_le_mul_right B (Nat.mul_le_mul_left (K - A) hn)
  exact sr_lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h3' h4)

/-- Stark kontrahierend (`2·3^o ≤ 2^k`): jedes `n ≥ 2^k` fällt nach `k` Schritten. -/
theorem strong_contraction_descent {k n : Nat} (h3 : 2 * 3 ^ oddsT k n ≤ 2 ^ k)
    (hn : 2 ^ k ≤ n) : Titer k n < n := by
  have hpos : 0 < 3 ^ oddsT k n := Nat.pow_pos (by decide)
  have hB : 1 ≤ 2 ^ oddsT k n := Nat.one_le_two_pow
  apply smallest_rep_descent (by omega) _ hn
  have : 3 ^ oddsT k n * 1 < (2 ^ k - 3 ^ oddsT k n + 1) * 2 ^ oddsT k n :=
    Nat.mul_lt_mul_of_lt_of_le (by omega) hB (by omega)
  omega

/-- Ein Bahnminimum in einem stark kontrahierenden Fenster ist kleiner als `2^k`. -/
theorem min_below_window {m k : Nat} (h3 : 2 * 3 ^ oddsT k m ≤ 2 ^ k)
    (hmin : ∀ j, m ≤ Titer j m) : m < 2 ^ k := by
  by_cases hn : 2 ^ k ≤ m
  · have := strong_contraction_descent h3 hn
    have := hmin k
    omega
  · omega

end Collatz
