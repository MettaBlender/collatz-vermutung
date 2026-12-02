import Collatz.MinPrefixDichotomy

/-!
# Satz 140: Elementare Lücke 13 und das Prinzip für `O ≤ 6`

Verschärfung von Satz 138, weiterhin ohne Baker: Ist `k ≥ 6` und `3^O < 2^k`, so ist
`2^k − 3^O ≥ 13`. Die Lücke 13 wird bei `256 − 243` angenommen, ist also scharf.

Beweis durch Kongruenzen modulo `5440 = 64 · 5 · 17`:
* `3^16 ≡ 1 (mod 5440)`, also hängt `3^O mod 5440` nur von `O mod 16` ab;
* für `k ≥ 6` ist `2^k = 64 · 2^(k−6)` und `2^8 ≡ 1 (mod 85)`, also hängt
  `2^k mod 5440 = 64 · (2^(k−6) mod 85)` nur von `(k − 6) mod 8` ab;
* für keine der `16 · 8` Restklassen und kein `d ∈ {1, …, 12}` ist
  `3^O + d ≡ 2^k (mod 5440)` (endliche Prüfung mit `decide`).

Das ist eine Aussage für alle `k, O`, keine Rechenschranke: die endliche Prüfung läuft
über Restklassen. Folgerung mit Satz 135: Für `k ≥ 6` und höchstens sechs ungerade
Schritte gilt das Prinzip des kleinsten Vertreters immer, denn
`3^O < 14 · 2^O ≤ (2^k − 3^O + 1) · 2^O` für `O ≤ 6`. Für `O = 7` reicht 13 nicht mehr
(`3^7 = 2187 > 14 · 128`). Jede feste Lücke deckt nur endlich viele `O` ab; für alle `O`
braucht man eine wachsende Lücke `≳ (3/2)^O` (Baker, Satz 136).
-/

namespace Collatz

private theorem pg13_pow_mod_period {b n M : Nat} (h : b ^ n % M = 1) (x : Nat) :
    b ^ x % M = b ^ (x % n) % M := by
  have hx : b ^ x = (b ^ n) ^ (x / n) * b ^ (x % n) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  have h1 : 1 % M = 1 := by rw [← h, Nat.mod_mod]
  rw [hx, Nat.mul_mod, Nat.pow_mod, h, Nat.one_pow, h1, Nat.one_mul, Nat.mod_mod]

private theorem pg13_table : ∀ a, a < 16 → ∀ b, b < 8 → ∀ d, d < 13 → 1 ≤ d →
    (3 ^ a % 5440 + d) % 5440 ≠ 64 * (2 ^ b % 85) := by
  decide

/-- Elementare Lücke 13: `k ≥ 6`, `3^O < 2^k` ⇒ `3^O + 13 ≤ 2^k`. -/
theorem power_gap_thirteen {k O : Nat} (hk : 6 ≤ k) (h : 3 ^ O < 2 ^ k) :
    3 ^ O + 13 ≤ 2 ^ k := by
  have h3 : 3 ^ O % 5440 = 3 ^ (O % 16) % 5440 :=
    pg13_pow_mod_period (by decide) O
  have h2 : 2 ^ (k - 6) % 85 = 2 ^ ((k - 6) % 8) % 85 :=
    pg13_pow_mod_period (by decide) (k - 6)
  have hk2 : 2 ^ k = 64 * 2 ^ (k - 6) := by
    rw [show (64 : Nat) = 2 ^ 6 by rfl, ← Nat.pow_add]; congr 1; omega
  have hm : 2 ^ k % 5440 = 64 * (2 ^ (k - 6) % 85) := by
    rw [hk2, show (5440 : Nat) = 64 * 85 by rfl, Nat.mul_mod_mul_left]
  have ha := Nat.mod_lt O (show 0 < 16 by decide)
  have hb := Nat.mod_lt (k - 6) (show 0 < 8 by decide)
  apply Nat.le_of_not_lt
  intro hlt
  have ht := pg13_table (O % 16) ha ((k - 6) % 8) hb (2 ^ k - 3 ^ O) (by omega) (by omega)
  apply ht
  rw [← h3, ← h2, ← hm]
  omega

/-- Das Prinzip des kleinsten Vertreters für höchstens sechs ungerade Schritte. -/
theorem smallest_rep_six_odds {k n : Nat} (hk : 6 ≤ k) (h3 : 3 ^ oddsT k n < 2 ^ k)
    (ho : oddsT k n ≤ 6) (hn : 2 ^ k ≤ n) : Titer k n < n := by
  apply smallest_rep_descent h3 _ hn
  have hgap := power_gap_thirteen hk h3
  generalize hO : oddsT k n = O at *
  have hsmall : 3 ^ O < 14 * 2 ^ O := by
    rcases (show O = 0 ∨ O = 1 ∨ O = 2 ∨ O = 3 ∨ O = 4 ∨ O = 5 ∨ O = 6 by omega) with
      h | h | h | h | h | h | h <;> subst h <;> decide
  have h14 : 14 ≤ 2 ^ k - 3 ^ O + 1 := by omega
  have := Nat.mul_le_mul_right (2 ^ O) h14
  omega

/-- Am Bahnminimum wächst jedes Anfangsfenster mit `k ≥ 6` und höchstens sechs
ungeraden Schritten. -/
theorem min_prefix_six_odds {m k : Nat} (hmin : ∀ j, m ≤ Titer j m) (hk6 : 6 ≤ k)
    (hk : 2 ^ k ≤ m) (ho : oddsT k m ≤ 6) : 2 ^ k ≤ 3 ^ oddsT k m := by
  apply Nat.le_of_not_lt
  intro h3
  have := smallest_rep_six_odds hk6 h3 ho hk
  have := hmin k
  omega

end Collatz
