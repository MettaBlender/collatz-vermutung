import Collatz.CycleSum

/-!
# Satz 98: Gleichgewicht zwischen geraden und ungeraden Zyklus-Elementen

Liegen alle Elemente `n_j` (`j < k`) im Intervall `[μ, M]`, so gilt
`S_O ≥ O·μ` und `S_E ≤ E·M` mit `E = k − O`. Zusammen mit Satz 95 (`S_E = S_O + O`)
folgt für jeden T-Zyklus der Länge `p` mit Minimum `μ` und Maximum `M`:

  `O · (μ + 1) ≤ (p − O) · M`.

Die geraden Elemente müssen also «genug Masse» tragen: Je kleiner `M/μ`, desto mehr
gerade Schritte braucht der Zyklus. Ehrlich: Mit den bekannten Schranken für `M/μ`
schliesst das allein keinen Zyklus aus.
-/

namespace Collatz

private theorem oddsT_le : ∀ k n, oddsT k n ≤ k := by
  intro k
  induction k with
  | zero => intro n; simp [oddsT]
  | succ k ih =>
    intro n
    have := ih (T n)
    simp only [oddsT]
    split <;> omega

theorem sumOddT_ge (μ : Nat) : ∀ k n, (∀ j, j < k → μ ≤ Titer j n) →
    oddsT k n * μ ≤ sumOddT k n := by
  intro k
  induction k with
  | zero => intro n _; simp [oddsT, sumOddT]
  | succ k ih =>
    intro n h
    have h0 : μ ≤ n := h 0 (by omega)
    have h' := ih (T n) (fun j hj => h (j + 1) (by omega))
    simp only [oddsT, sumOddT]
    by_cases hn : n % 2 = 1
    · rw [if_pos hn, if_pos hn, Nat.add_mul, Nat.one_mul]; omega
    · rw [if_neg hn, if_neg hn, Nat.zero_add, Nat.zero_add]; omega

theorem sumEvenT_le (M : Nat) : ∀ k n, (∀ j, j < k → Titer j n ≤ M) →
    sumEvenT k n + oddsT k n * M ≤ k * M := by
  intro k
  induction k with
  | zero => intro n _; simp [oddsT, sumEvenT]
  | succ k ih =>
    intro n h
    have h0 : n ≤ M := h 0 (by omega)
    have h' := ih (T n) (fun j hj => h (j + 1) (by omega))
    simp only [oddsT, sumEvenT]
    rw [Nat.succ_mul]
    by_cases hn : n % 2 = 0
    · have h1 : ¬ n % 2 = 1 := by omega
      rw [if_pos hn, if_neg h1, Nat.zero_add]; omega
    · have h1 : n % 2 = 1 := by omega
      rw [if_neg hn, if_pos h1, Nat.add_mul, Nat.one_mul]; omega

/-- **Satz 98.** In jedem T-Zyklus mit Elementen in `[μ, M]` gilt
`O·(μ+1) + O·M ≤ p·M`, also `O·(μ+1) ≤ (p − O)·M`. -/
theorem cycle_balance {n p μ M : Nat} (hc : Titer p n = n)
    (hlo : ∀ j, j < p → μ ≤ Titer j n) (hhi : ∀ j, j < p → Titer j n ≤ M) :
    oddsT p n * (μ + 1) + oddsT p n * M ≤ p * M := by
  have e := cycle_sum_identity hc
  have a := sumOddT_ge μ p n hlo
  have b := sumEvenT_le M p n hhi
  rw [Nat.mul_add, Nat.mul_one]
  omega

end Collatz
