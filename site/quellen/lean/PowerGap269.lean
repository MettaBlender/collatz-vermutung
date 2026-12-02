import Collatz.PowerGap13

/-!
# Satz 141: Elementare Lücke 269 und das Prinzip für `O ≤ 13`

Weitere Verschärfung von Satz 138 und 140, immer noch ohne Baker: Ist `k ≥ 9` und
`3^O < 2^k`, so ist `2^k − 3^O ≥ 269`. Die Schranke ist scharf: `512 − 243 = 269`.

Beweis durch Kongruenzen modulo `M = 512 · 17 · 257 = 2236928`:
* `3^256 ≡ 1 (mod M)`, also hängt `3^O mod M` nur von `O mod 256` ab;
* für `k ≥ 9` ist `2^k = 512 · 2^(k−9)` und `2^16 ≡ 1 (mod 17 · 257)`, also hängt
  `2^k mod M = 512 · (2^(k−9) mod 4369)` nur von `(k − 9) mod 16` ab;
* für alle `256 · 16` Restklassenpaare ist `(2^k − 3^O) mod M ≥ 269`
  (endliche Prüfung über Restklassen mit `decide`).

Interessant: Das Minimum über alle Restklassenpaare ist genau 269, die Kongruenzen
modulo `M` sehen also die wahre Lücke exakt.

Folgerung mit Satz 135: Für `k ≥ 9` und höchstens 13 ungerade Schritte fällt jedes
`n ≥ 2^k`, denn `3^O < 270 · 2^O` für `O ≤ 13`. Bei `O = 14` reicht 269 nicht mehr.
Jede feste Lücke deckt nur endlich viele `O` ab; für alle `O` braucht man eine
wachsende Lücke `≳ (3/2)^O` (Baker, Satz 136).
-/

namespace Collatz

private theorem pg269_pow_mod_period {b n M : Nat} (h : b ^ n % M = 1) (x : Nat) :
    b ^ x % M = b ^ (x % n) % M := by
  have hx : b ^ x = (b ^ n) ^ (x / n) * b ^ (x % n) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  have h1 : 1 % M = 1 := by rw [← h, Nat.mod_mod]
  rw [hx, Nat.mul_mod, Nat.pow_mod, h, Nat.one_pow, h1, Nat.one_mul, Nat.mod_mod]

set_option maxRecDepth 100000 in
private theorem pg269_table : ∀ a, a < 256 → ∀ b, b < 16 →
    269 ≤ (512 * (2 ^ b % 4369) + 2236928 - 3 ^ a % 2236928) % 2236928 := by
  decide

private theorem pg269_small : ∀ O, O < 14 → 3 ^ O < 270 * 2 ^ O := by
  decide

/-- Elementare Lücke 269: `k ≥ 9`, `3^O < 2^k` ⇒ `3^O + 269 ≤ 2^k`. -/
theorem power_gap_269 {k O : Nat} (hk : 9 ≤ k) (h : 3 ^ O < 2 ^ k) :
    3 ^ O + 269 ≤ 2 ^ k := by
  have h3 : 3 ^ O % 2236928 = 3 ^ (O % 256) % 2236928 :=
    pg269_pow_mod_period (by decide) O
  have h2 : 2 ^ (k - 9) % 4369 = 2 ^ ((k - 9) % 16) % 4369 :=
    pg269_pow_mod_period (by decide) (k - 9)
  have hk2 : 2 ^ k = 512 * 2 ^ (k - 9) := by
    rw [show (512 : Nat) = 2 ^ 9 by rfl, ← Nat.pow_add]; congr 1; omega
  have hm : 2 ^ k % 2236928 = 512 * (2 ^ (k - 9) % 4369) := by
    rw [hk2, show (2236928 : Nat) = 512 * 4369 by rfl, Nat.mul_mod_mul_left]
  have ha := Nat.mod_lt O (show 0 < 256 by decide)
  have hb := Nat.mod_lt (k - 9) (show 0 < 16 by decide)
  have ht := pg269_table (O % 256) ha ((k - 9) % 16) hb
  rw [← h2, ← hm, ← h3] at ht
  have hlt := Nat.mod_lt (3 ^ O) (show 0 < 2236928 by decide)
  omega

/-- Das Prinzip des kleinsten Vertreters für höchstens 13 ungerade Schritte. -/
theorem smallest_rep_thirteen_odds {k n : Nat} (hk : 9 ≤ k) (h3 : 3 ^ oddsT k n < 2 ^ k)
    (ho : oddsT k n ≤ 13) (hn : 2 ^ k ≤ n) : Titer k n < n := by
  apply smallest_rep_descent h3 _ hn
  have hgap := power_gap_269 hk h3
  generalize hO : oddsT k n = O at *
  have hsmall : 3 ^ O < 270 * 2 ^ O := pg269_small O (by omega)
  have h270 : 270 ≤ 2 ^ k - 3 ^ O + 1 := by omega
  have := Nat.mul_le_mul_right (2 ^ O) h270
  omega

/-- Am Bahnminimum wächst jedes Anfangsfenster mit `k ≥ 9` und höchstens 13
ungeraden Schritten. -/
theorem min_prefix_thirteen_odds {m k : Nat} (hmin : ∀ j, m ≤ Titer j m) (hk9 : 9 ≤ k)
    (hk : 2 ^ k ≤ m) (ho : oddsT k m ≤ 13) : 2 ^ k ≤ 3 ^ oddsT k m := by
  apply Nat.le_of_not_lt
  intro h3
  have := smallest_rep_thirteen_odds hk9 h3 ho hk
  have := hmin k
  omega

end Collatz
