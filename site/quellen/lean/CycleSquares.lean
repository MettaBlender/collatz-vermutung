import Collatz.CycleSum

/-!
# Satz 96: Quadratsummen-Identität für T-Bahnen und T-Zyklen

Neben der linearen Identität aus Satz 95 gibt es eine exakte quadratische.
Mit `Q_E(k,n) = Σ_{n_j gerade} n_j²` und `Q_O(k,n) = Σ_{n_j ungerade} n_j²` (über `j < k`)
liefert Teleskopieren von `4·T(n)² = n²` (gerade) bzw. `= 9n² + 6n + 1` (ungerade):

  `3·Q_E + 4·T^k(n)² = 5·Q_O + 6·S_O + O + 4·n²`.

Für einen Zyklus `T^p(n) = n` folgt

  `3·Q_E = 5·Q_O + 6·S_O + O`.

Zusammen mit Satz 95 (`S_E = S_O + O`) sind das zwei exakte, voneinander unabhängige
Momenten-Bedingungen an jeden Zyklus.
-/

namespace Collatz

/-- Summe der Quadrate der geraden Bahnelemente. -/
def sqEvenT : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then n * n else 0) + sqEvenT k (T n)

/-- Summe der Quadrate der ungeraden Bahnelemente. -/
def sqOddT : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then n * n else 0) + sqOddT k (T n)

theorem orbit_square_identity : ∀ k n,
    3 * sqEvenT k n + 4 * (Titer k n * Titer k n)
      = 5 * sqOddT k n + 6 * sumOddT k n + oddsT k n + 4 * (n * n) := by
  intro k
  induction k with
  | zero => intro n; simp [sqEvenT, sqOddT, sumOddT, oddsT, Titer]
  | succ k ih =>
    intro n
    have h := ih (T n)
    simp only [sqEvenT, sqOddT, sumOddT, oddsT, Titer]
    by_cases hn : n % 2 = 0
    · have h1 : ¬ n % 2 = 1 := by omega
      have hT : n = 2 * T n := by simp [T, hn]; omega
      have hsq : n * n = 4 * (T n * T n) := by
        generalize T n = m at hT
        subst hT
        rw [Nat.mul_mul_mul_comm]
      rw [if_pos hn, if_neg h1, if_neg h1, if_neg h1]
      omega
    · have h1 : n % 2 = 1 := by omega
      have hT : 2 * T n = 3 * n + 1 := by simp [T, hn]; omega
      have e : (2 * T n) * (2 * T n) = (3 * n + 1) * (3 * n + 1) := by rw [hT]
      have e1 : (2 * T n) * (2 * T n) = 4 * (T n * T n) := by
        rw [Nat.mul_mul_mul_comm]
      have e2 : (3 * n + 1) * (3 * n + 1) = 9 * (n * n) + 6 * n + 1 := by
        have : (3 * n) * (3 * n) = 9 * (n * n) := by rw [Nat.mul_mul_mul_comm]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      rw [if_neg hn, if_pos h1, if_pos h1, if_pos h1]
      omega

/-- **Satz 96.** In jedem T-Zyklus gilt `3·Q_E = 5·Q_O + 6·S_O + O`. -/
theorem cycle_square_identity {n p : Nat} (hc : Titer p n = n) :
    3 * sqEvenT p n = 5 * sqOddT p n + 6 * sumOddT p n + oddsT p n := by
  have := orbit_square_identity p n
  rw [hc] at this
  omega

/-- Folgerung: In jedem Zyklus mit einem ungeraden Element ist `3·Q_E > 5·Q_O`;
die geraden Elemente sind also im quadratischen Mittel deutlich grösser. -/
theorem cycle_square_gt {n p : Nat} (hc : Titer p n = n) (hO : 1 ≤ oddsT p n) :
    5 * sqOddT p n < 3 * sqEvenT p n := by
  have := cycle_square_identity hc
  omega

end Collatz
