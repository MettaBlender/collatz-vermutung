import Collatz.SmallestRepresentative

/-!
# Satz 138: Elementare Lücke zwischen `2^k` und `3^O` und das Prinzip für kleine `O`

Ohne Baker gilt elementar: Ist `k ≥ 3` und `3^O < 2^k`, so ist `2^k − 3^O ≥ 5`.

* `2^k − 3^O` ist ungerade (also ≠ 2, 4),
* nicht durch 3 teilbar, falls `O ≥ 1` (also ≠ 3); für `O = 0` ist es `2^k − 1 ≥ 7`,
* und ≠ 1, denn `3^O + 1 ≡ 2` oder `4 (mod 8)`, aber `2^k ≡ 0 (mod 8)`
  (die eine Hälfte des Satzes von Gersonides, 1343).

Folgerung mit Satz 135: Für `k ≥ 3` und höchstens `O ≤ 4` ungerade Schritte gilt das
Prinzip des kleinsten Vertreters immer, denn `3^O < 6 · 2^O ≤ (2^k − 3^O + 1) · 2^O`.
Für grössere `O` reicht die elementare Lücke 5 nicht; dort braucht man die wachsende
Lücke `≳ (3/2)^O`, also Baker-Typ-Abschätzungen (Satz 136).
-/

namespace Collatz

private theorem pg_three_pow_mod8 : ∀ O, 3 ^ O % 8 = 1 ∨ 3 ^ O % 8 = 3 := by
  intro O
  induction O with
  | zero => left; decide
  | succ O ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h <;> omega

private theorem pg_two_pow_mod8 (k : Nat) (hk : 3 ≤ k) : 2 ^ k % 8 = 0 := by
  have : 2 ^ k = 2 ^ (k - 3) * 8 := by
    rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_add, Nat.sub_add_cancel hk]
  omega

private theorem pg_two_pow_mod3 : ∀ k, 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  intro k
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h <;> omega

private theorem pg_three_pow_mod3 (O : Nat) (hO : 1 ≤ O) : 3 ^ O % 3 = 0 := by
  have : 3 ^ O = 3 ^ (O - 1) * 3 := by
    rw [← Nat.pow_succ]; congr 1; omega
  omega

private theorem pg_three_pow_odd : ∀ O, 3 ^ O % 2 = 1 := by
  intro O
  induction O with
  | zero => decide
  | succ O ih => rw [Nat.pow_succ]; omega

/-- Elementare Lücke: `k ≥ 3`, `3^O < 2^k` ⇒ `3^O + 5 ≤ 2^k`. -/
theorem power_gap_five {k O : Nat} (hk : 3 ≤ k) (h : 3 ^ O < 2 ^ k) : 3 ^ O + 5 ≤ 2 ^ k := by
  have h8 := pg_two_pow_mod8 k hk
  have h38 := pg_three_pow_mod8 O
  have h2 := pg_two_pow_mod3 k
  have hodd := pg_three_pow_odd O
  by_cases hO : 1 ≤ O
  · have h33 := pg_three_pow_mod3 O hO
    omega
  · have : O = 0 := by omega
    subst this
    have : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
      simpa using this
    simp at h ⊢
    omega

/-- Das Prinzip des kleinsten Vertreters für höchstens vier ungerade Schritte. -/
theorem smallest_rep_small_odds {k n : Nat} (hk : 3 ≤ k) (h3 : 3 ^ oddsT k n < 2 ^ k)
    (ho : oddsT k n ≤ 4) (hn : 2 ^ k ≤ n) : Titer k n < n := by
  apply smallest_rep_descent h3 _ hn
  have hgap := power_gap_five hk h3
  generalize hO : oddsT k n = O at *
  have hsmall : 3 ^ O < 6 * 2 ^ O := by
    rcases (show O = 0 ∨ O = 1 ∨ O = 2 ∨ O = 3 ∨ O = 4 by omega) with
      h | h | h | h | h <;> subst h <;> decide
  have h6 : 6 ≤ 2 ^ k - 3 ^ O + 1 := by omega
  have := Nat.mul_le_mul_right (2 ^ O) h6
  omega

end Collatz
