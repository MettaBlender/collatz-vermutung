import Collatz.PowerGap269

/-!
# Satz 142: Stoppzeit und Koeffizienten-Stoppzeit stimmen für Fenster bis Länge 22 überein

Terras' Koeffizienten-Stoppzeit-Vermutung (offen) sagt: `T^j(n) < n` genau dann, wenn
`3^o < 2^j` (mit `o` = Zahl der ungeraden Schritte unter den ersten `j`). Die Richtung
„⇒" gilt immer (`coeff_of_descent`). Für die Richtung „⇐" kannte das Repo bisher nur
`n ≥ 3^o · 2^j` (`descent_of_coeff_large`).

Hier: Für jede Fensterlänge `1 ≤ k ≤ 22` und **jedes** `n ≥ 2^k` gilt
`T^k(n) < n  ⟺  3^o < 2^k`.

Beweis: Aus `3^o < 2^k ≤ 2^22` folgt `o ≤ 13`. Dann greift je nach `k` die elementare
Lücke aus Satz 138 (`k ≥ 3`, `o ≤ 4`), Satz 140 (`k ≥ 6`, `o ≤ 6`) oder Satz 141
(`k ≥ 9`, `o ≤ 13`) zusammen mit dem Prinzip des kleinsten Vertreters (Satz 135); für
`k ≤ 2` direkt Satz 135. Es ist eine allgemeine Aussage über alle `n`, keine Rechenschranke
über Zahlen. Ehrlich: Für `k ≥ 23` reicht die Lücke 269 nicht mehr, und für alle `k`
zugleich bräuchte man eine mit `(3/2)^o` wachsende Lücke (Baker).
-/

namespace Collatz

private theorem sa22_odds_le {k O : Nat} (hk : k ≤ 22) (h : 3 ^ O < 2 ^ k) : O ≤ 13 := by
  apply Nat.le_of_not_lt
  intro hO
  have h1 : 3 ^ 14 ≤ 3 ^ O := Nat.pow_le_pow_right (by decide) hO
  have h2 : 2 ^ k ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) hk
  have : (2 : Nat) ^ 22 < 3 ^ 14 := by decide
  omega

private theorem sa22_small_k {k n : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (h3 : 3 ^ oddsT k n < 2 ^ k) (hn : 2 ^ k ≤ n) : Titer k n < n := by
  apply smallest_rep_descent h3 _ hn
  generalize oddsT k n = O at *
  rcases (show k = 1 ∨ k = 2 by omega) with h | h <;> subst h
  · have : O = 0 := by
      apply Nat.le_zero.mp; apply Nat.le_of_not_lt; intro hO
      have : 3 ^ 1 ≤ 3 ^ O := Nat.pow_le_pow_right (by decide) hO
      simp at h3 this; omega
    subst this; decide
  · have : O ≤ 1 := by
      apply Nat.le_of_not_lt; intro hO
      have : 3 ^ 2 ≤ 3 ^ O := Nat.pow_le_pow_right (by decide) hO
      simp at h3 this; omega
    rcases (show O = 0 ∨ O = 1 by omega) with h | h <;> subst h <;> decide

/-- Hinreichende Richtung: Für `1 ≤ k ≤ 22`, `n ≥ 2^k` und `3^o < 2^k` fällt `n`. -/
theorem descent_of_coeff_upto22 {k n : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 22)
    (h3 : 3 ^ oddsT k n < 2 ^ k) (hn : 2 ^ k ≤ n) : Titer k n < n := by
  have ho := sa22_odds_le hk h3
  by_cases hk9 : 9 ≤ k
  · exact smallest_rep_thirteen_odds hk9 h3 ho hn
  by_cases hk6 : 6 ≤ k
  · have : oddsT k n ≤ 6 := by
      have := sa22_odds_le (k := 8) (by decide)
        (Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by omega)))
      apply Nat.le_of_not_lt; intro hO
      have h1 : 3 ^ 7 ≤ 3 ^ oddsT k n := Nat.pow_le_pow_right (by decide) hO
      have h2 : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2 : Nat) ^ 8 < 3 ^ 7 := by decide
      omega
    exact smallest_rep_six_odds hk6 h3 this hn
  by_cases hk3 : 3 ≤ k
  · have : oddsT k n ≤ 4 := by
      apply Nat.le_of_not_lt; intro hO
      have h1 : 3 ^ 5 ≤ 3 ^ oddsT k n := Nat.pow_le_pow_right (by decide) hO
      have h2 : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2 : Nat) ^ 5 < 3 ^ 5 := by decide
      omega
    exact smallest_rep_small_odds hk3 h3 this hn
  exact sa22_small_k hk1 (by omega) h3 hn

private theorem sa22_coeff_of_descent {n j : Nat} (h : Titer j n < n) :
    3 ^ oddsT j n < 2 ^ j := by
  have f := Titer_formula j n
  have h1 : 2 ^ j * Titer j n < 2 ^ j * n :=
    Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
  apply Nat.lt_of_not_le
  intro hle
  have := Nat.mul_le_mul_right n hle
  omega

/-- **Stoppzeit = Koeffizienten-Stoppzeit bis Fensterlänge 22**: Für `1 ≤ k ≤ 22` und
jedes `n ≥ 2^k` gilt `T^k(n) < n ⟺ 3^o < 2^k`. -/
theorem descent_iff_coeff_upto22 {k n : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 22) (hn : 2 ^ k ≤ n) :
    Titer k n < n ↔ 3 ^ oddsT k n < 2 ^ k :=
  ⟨sa22_coeff_of_descent, fun h3 => descent_of_coeff_upto22 hk1 hk h3 hn⟩

/-- Am Minimum einer Bahn mit `m ≥ 2^22` ist jedes Anfangsfenster der Länge `1..22`
nicht kontrahierend: `2^k ≤ 3^o`. -/
theorem min_windows_upto22 {m k : Nat} (hmin : ∀ j, m ≤ Titer j m) (hk1 : 1 ≤ k)
    (hk : k ≤ 22) (hm : 2 ^ 22 ≤ m) : 2 ^ k ≤ 3 ^ oddsT k m := by
  apply Nat.le_of_not_lt
  intro h3
  have h2 : 2 ^ k ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) hk
  have := descent_of_coeff_upto22 hk1 hk h3 (by omega)
  have := hmin k
  omega

end Collatz
