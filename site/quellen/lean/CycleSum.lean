import Collatz.Terras

/-!
# Satz 95: Summen-Identität für T-Bahnen und T-Zyklen

Für die Bahn `n_0 = n, n_{j+1} = T(n_j)` seien
`S_E(k,n) = Σ_{j<k, n_j gerade} n_j` und `S_O(k,n) = Σ_{j<k, n_j ungerade} n_j`.
Teleskopieren von `2·T(n_j) = n_j` (gerade) bzw. `= 3·n_j + 1` (ungerade) liefert
exakt, für alle `k` und `n`:

  `S_E(k,n) + 2·T^k(n) = S_O(k,n) + O_k(n) + 2·n`.

Für einen Zyklus `T^p(n) = n` folgt die geschlossene Identität

  `S_E = S_O + O`:

Die Summe der geraden Zyklus-Elemente ist genau die Summe der ungeraden plus deren
Anzahl. Insbesondere ist sie bei `O ≥ 1` echt grösser.
-/

namespace Collatz

/-- Summe der geraden Bahnelemente `n_j`, `j < k`. -/
def sumEvenT : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then n else 0) + sumEvenT k (T n)

/-- Summe der ungeraden Bahnelemente `n_j`, `j < k`. -/
def sumOddT : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then n else 0) + sumOddT k (T n)

theorem orbit_sum_identity : ∀ k n,
    sumEvenT k n + 2 * Titer k n = sumOddT k n + oddsT k n + 2 * n := by
  intro k
  induction k with
  | zero => intro n; simp [sumEvenT, sumOddT, oddsT, Titer]
  | succ k ih =>
    intro n
    have h := ih (T n)
    simp only [sumEvenT, sumOddT, oddsT, Titer]
    by_cases hn : n % 2 = 0
    · have hT : T n = n / 2 := by simp [T, hn]
      have h1 : ¬ n % 2 = 1 := by omega
      rw [if_pos hn, if_neg h1, if_neg h1]
      omega
    · have h1 : n % 2 = 1 := by omega
      have hT : T n = (3 * n + 1) / 2 := by simp [T, hn]
      rw [if_neg hn, if_pos h1, if_pos h1]
      omega

/-- **Satz 95.** In jedem T-Zyklus ist die Summe der geraden Elemente gleich der Summe
der ungeraden Elemente plus deren Anzahl. -/
theorem cycle_sum_identity {n p : Nat} (hc : Titer p n = n) :
    sumEvenT p n = sumOddT p n + oddsT p n := by
  have := orbit_sum_identity p n
  omega

/-- Folgerung: Enthält der Zyklus ein ungerades Element, so ist die Summe der geraden
Elemente echt grösser als die der ungeraden. -/
theorem cycle_even_sum_gt {n p : Nat} (hc : Titer p n = n) (hO : 1 ≤ oddsT p n) :
    sumOddT p n < sumEvenT p n := by
  have := cycle_sum_identity hc
  omega

end Collatz
