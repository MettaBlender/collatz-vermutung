import Collatz.Terras

/-!
# Satz 93: Untere Böhm–Sontacchi-Schranke und das Zyklus-Sandwich

Die Konstante `c_k(n)` aus `2^k · T^k(n) = 3^O · n + c_k(n)` ist eine Summe
`Σ 3^{O−1−i} · 2^{a_i}` mit verschiedenen Exponenten `a_i`. Sie ist daher mindestens
`Σ 3^{O−1−i} · 2^i = 3^O − 2^O`:

  `c_k(n) + 2^O ≥ 3^O`.

Für einen Zyklus `T^p(n) = n` folgt `n · (2^p − 3^O) = c_p(n)`, also

  `3^O · (n + 1) ≤ 2^p · n + 2^O`.

Zusammen mit Satz 91 (`2^p · μ^O ≤ (3μ+1)^O` für das Minimum `μ = n`) liegt `2^p·n`
in einem Sandwich zwischen `3^O(n+1) − 2^O` und `3^O n (1 + 1/(3n))^O`.

Ehrliche Bilanz: Beide Ränder sind für jedes `O ≥ 3` miteinander verträglich (für grosses `n`
ist die Lücke etwa `3^O·(O/3 − 1)`), daher schliesst dieses Sandwich allein keinen Zyklus
aus. Es ist genau die Lücke, die in der Forschung Baker plus Rechnung füllt.
-/

namespace Collatz

theorem cT_lower : ∀ k n, 3 ^ oddsT k n ≤ cT k n + 2 ^ oddsT k n := by
  intro k
  induction k with
  | zero => intro n; simp [cT, oddsT]
  | succ k ih =>
    intro n
    have h := ih (T n)
    simp only [cT, oddsT]
    have h32 : 2 ^ oddsT k (T n) ≤ 3 ^ oddsT k (T n) :=
      Nat.pow_le_pow_left (by decide) _
    by_cases hn : n % 2 = 1
    · rw [if_pos hn, if_pos hn, Nat.add_comm 1, Nat.pow_succ, Nat.pow_succ]
      generalize 3 ^ oddsT k (T n) = X at h h32 ⊢
      generalize 2 ^ oddsT k (T n) = Y at h h32 ⊢
      generalize cT k (T n) = c at h ⊢
      omega
    · rw [if_neg hn, if_neg hn, Nat.zero_add, Nat.zero_add]
      generalize 3 ^ oddsT k (T n) = X at h h32 ⊢
      generalize 2 ^ oddsT k (T n) = Y at h h32 ⊢
      generalize cT k (T n) = c at h ⊢
      omega

/-- Satz 93: In jedem Zyklus `T^p(n) = n` gilt `3^O·(n+1) ≤ 2^p·n + 2^O`. -/
theorem cycle_lower_sandwich {n p : Nat} (hc : Titer p n = n) :
    3 ^ oddsT p n * (n + 1) ≤ 2 ^ p * n + 2 ^ oddsT p n := by
  have f := Titer_formula p n
  rw [hc] at f
  have l := cT_lower p n
  rw [Nat.mul_add, Nat.mul_one]
  omega

end Collatz
