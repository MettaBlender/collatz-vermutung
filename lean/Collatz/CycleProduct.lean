import Collatz.Terras

/-!
# Satz 91: Produktschranke entlang einer Bahn, die nie unter μ fällt

Ein ungerader Schritt macht aus `x` den Wert `(3x+1)/2`. Ist `x ≥ μ`, so gilt
`(3x+1)·μ ≤ x·(3μ+1)`: jeder Aufstieg ist höchstens um den Faktor `(3μ+1)/(2μ)` grösser
als `x`. Entlang von `k` Schritten mit `O` ungeraden Gliedern folgt

  `2^k · T^k(n) · μ^O ≤ n · (3μ+1)^O`,

solange alle Glieder `≥ μ` sind. Für einen Zyklus (`T^p(n) = n`) mit Minimum `μ` heisst das

  `2^p · μ^O ≤ (3μ+1)^O`.

Das ist die direkte Zyklus-Ungleichung für die echte Collatz-Abbildung, ohne
Block-Zerlegung. Sie ist das Gegenstück zu `2^L μ^k < 3^O (μ+1)^k` (Satz 77b).
-/

namespace Collatz

theorem orbit_product_bound (μ : Nat) : ∀ k n, (∀ j, j < k → μ ≤ Titer j n) →
    2 ^ k * Titer k n * μ ^ oddsT k n ≤ n * (3 * μ + 1) ^ oddsT k n := by
  intro k
  induction k with
  | zero => intro n _; simp [Titer, oddsT]
  | succ k ih =>
    intro n h
    have hn : μ ≤ n := h 0 (Nat.succ_pos k)
    have h' : ∀ j, j < k → μ ≤ Titer j (T n) := fun j hj => by
      have := h (j + 1) (by omega)
      simpa [Titer] using this
    have ihn := ih (T n) h'
    show 2 ^ (k + 1) * Titer k (T n) * μ ^ ((if n % 2 = 1 then 1 else 0) + oddsT k (T n))
      ≤ n * (3 * μ + 1) ^ ((if n % 2 = 1 then 1 else 0) + oddsT k (T n))
    have ht : (if n % 2 = 1 then 3 * n + 1 else n) = 2 * T n := by
      unfold T; split <;> split <;> omega
    by_cases hp : n % 2 = 1
    · simp only [hp, if_true] at ht ⊢
      have key : (3 * n + 1) * μ ≤ n * (3 * μ + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have e : 3 * n * μ = n * (3 * μ) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
        exact Nat.add_le_add (Nat.le_of_eq e) hn
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_one]
      calc 2 ^ (k + 1) * Titer k (T n) * (μ * μ ^ oddsT k (T n))
          = 2 * μ * (2 ^ k * Titer k (T n) * μ ^ oddsT k (T n)) := by
            simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ 2 * μ * (T n * (3 * μ + 1) ^ oddsT k (T n)) := Nat.mul_le_mul_left _ ihn
        _ = (2 * T n) * μ * (3 * μ + 1) ^ oddsT k (T n) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = (3 * n + 1) * μ * (3 * μ + 1) ^ oddsT k (T n) := by rw [ht]
        _ ≤ n * (3 * μ + 1) * (3 * μ + 1) ^ oddsT k (T n) := Nat.mul_le_mul_right _ key
        _ = n * ((3 * μ + 1) * (3 * μ + 1) ^ oddsT k (T n)) := by rw [Nat.mul_assoc]
        _ = n * (3 * μ + 1) ^ (1 + oddsT k (T n)) := by
            rw [Nat.pow_add, Nat.pow_one]
    · simp only [hp, if_false] at ht ⊢
      simp only [Nat.zero_add]
      calc 2 ^ (k + 1) * Titer k (T n) * μ ^ oddsT k (T n)
          = 2 * (2 ^ k * Titer k (T n) * μ ^ oddsT k (T n)) := by
            simp only [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ 2 * (T n * (3 * μ + 1) ^ oddsT k (T n)) := Nat.mul_le_mul_left _ ihn
        _ = (2 * T n) * (3 * μ + 1) ^ oddsT k (T n) := by rw [Nat.mul_assoc]
        _ = n * (3 * μ + 1) ^ oddsT k (T n) := by rw [← ht]

/-- Satz 91: Für einen Zyklus `T^p(n) = n` mit Minimum `μ = n` gilt
`2^p · μ^O ≤ (3μ+1)^O`, wobei `O` die Zahl der ungeraden Glieder ist. -/
theorem cycle_product_bound {n p : Nat} (hc : Titer p n = n) (hmin : ∀ j, n ≤ Titer j n)
    (h0 : 0 < n) :
    2 ^ p * n ^ oddsT p n ≤ (3 * n + 1) ^ oddsT p n := by
  have b := orbit_product_bound n p n (fun j _ => hmin j)
  rw [hc] at b
  have : 2 ^ p * n ^ oddsT p n * n ≤ (3 * n + 1) ^ oddsT p n * n := by
    calc 2 ^ p * n ^ oddsT p n * n = 2 ^ p * n * n ^ oddsT p n := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ n * (3 * n + 1) ^ oddsT p n := b
      _ = (3 * n + 1) ^ oddsT p n * n := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right this h0

end Collatz
