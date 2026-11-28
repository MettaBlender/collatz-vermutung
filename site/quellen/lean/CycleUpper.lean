import Collatz.Terras

/-!
# Satz 94: Obere Böhm–Sontacchi-Schranke, gültig für jedes Zyklus-Element

Die Konstante `c_k(n) = Σ 3^{O−1−i}·2^{a_i}` hat höchstens die Exponenten
`a_i ≤ k − O + i`. Daher gilt `c_k(n) ≤ 2^{k−O}·(3^O − 2^O)`, hier ohne Subtraktion als

  `c_k(n) · 2^O + 2^k · 2^O ≤ 2^k · 3^O`.

Für einen Zyklus `T^p(n) = n` folgt

  `2^O · (2^p − 3^O) · n ≤ 2^p · (3^O − 2^O)`.

Das gilt für **jedes** Element `n` des Zyklus (jedes ist Startpunkt), also auch für das
Maximum. Mit Satz 93 (untere Schranke) liegt jedes Zyklus-Element zwischen
`(3^O − 2^O)/(2^p − 3^O)` und `2^{p−O}(3^O − 2^O)/(2^p − 3^O)`.
-/

namespace Collatz

private theorem oddsT_le_k : ∀ k n, oddsT k n ≤ k := by
  intro k
  induction k with
  | zero => intro n; simp [oddsT]
  | succ k ih =>
    intro n
    have := ih (T n)
    simp only [oddsT]
    split <;> omega

theorem cT_upper : ∀ k n,
    cT k n * 2 ^ oddsT k n + 2 ^ k * 2 ^ oddsT k n ≤ 2 ^ k * 3 ^ oddsT k n := by
  intro k
  induction k with
  | zero => intro n; simp [cT, oddsT]
  | succ k ih =>
    intro n
    have h := ih (T n)
    have hle : 2 ^ oddsT k (T n) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (oddsT_le_k k (T n))
    simp only [cT, oddsT]
    by_cases hn : n % 2 = 1
    · rw [if_pos hn, if_pos hn, Nat.add_comm 1, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      generalize 3 ^ oddsT k (T n) = X at h hle ⊢
      generalize 2 ^ oddsT k (T n) = Y at h hle ⊢
      generalize 2 ^ k = P at h hle ⊢
      generalize cT k (T n) = c at h ⊢
      have h1 : X * Y ≤ P * X := by rw [Nat.mul_comm P X]; exact Nat.mul_le_mul_left X hle
      have e1 : (X + 2 * c) * (Y * 2) + (P * 2) * (Y * 2)
          = 2 * (X * Y) + 2 * (2 * (c * Y)) + 2 * (2 * (P * Y)) := by
        simp only [Nat.add_mul]; ac_rfl
      have e2 : (P * 2) * (X * 3) = 2 * (3 * (P * X)) := by ac_rfl
      rw [e1, e2]; omega
    · rw [if_neg hn, if_neg hn, Nat.zero_add, Nat.zero_add, Nat.pow_succ]
      generalize 3 ^ oddsT k (T n) = X at h ⊢
      generalize 2 ^ oddsT k (T n) = Y at h ⊢
      generalize 2 ^ k = P at h ⊢
      generalize cT k (T n) = c at h ⊢
      have e1 : 2 * c * Y + P * 2 * Y = 2 * (c * Y) + 2 * (P * Y) := by
        simp only [Nat.mul_assoc]; ac_rfl
      have e2 : P * 2 * X = 2 * (P * X) := by ac_rfl
      rw [e1, e2]; omega

/-- Satz 94: Für jedes Element `n` eines Zyklus `T^p(n) = n` gilt
`2^O·(2^p − 3^O)·n ≤ 2^p·(3^O − 2^O)`, subtraktionsfrei geschrieben. -/
theorem cycle_upper_sandwich {n p : Nat} (hc : Titer p n = n) :
    2 ^ p * n * 2 ^ oddsT p n + 2 ^ p * 2 ^ oddsT p n
      ≤ 2 ^ p * 3 ^ oddsT p n + 3 ^ oddsT p n * n * 2 ^ oddsT p n := by
  have f := Titer_formula p n
  rw [hc] at f
  have u := cT_upper p n
  have g : 2 ^ p * n * 2 ^ oddsT p n
      = 3 ^ oddsT p n * n * 2 ^ oddsT p n + cT p n * 2 ^ oddsT p n := by
    rw [f, Nat.add_mul]
  rw [g]; omega

end Collatz
