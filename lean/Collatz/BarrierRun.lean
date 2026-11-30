import Collatz.TwoAdicBarrier
import Collatz.CycleRun

/-!
# Satz 108: 2-adisch trifft archimedisch

Satz 107 zeigt, dass Restklassen-Argumente allein den 2-adischen Fixpunkt `-1` nicht
ausschliessen können. Hier wird die 2-adische Information mit der Grössenbedingung
verbunden.

1. **Lauf aus der −1-Klasse.** Ist `x ≡ -1 (mod 2^r)`, so sind `x, T x, …, T^(r-1) x`
   alle ungerade (iteriere Satz 107).
2. **Kombination mit Satz 100.** Liegt ein Glied eines Zyklus mit `p` Schritten und
   `O ≥ 1` ungeraden Schritten in der Klasse `-1 mod 2^r` (`r ≥ 1`), so gilt
   `3^r · 2^O ≤ 2^r · 2^p`, also `(3/2)^r ≤ 2^E` mit `E = p - O`.

Ein Zyklus kann der 2-adischen Zahl `-1` also nur bis zur Tiefe `r ≤ E / log₂(3/2)`
nahekommen. Das ist das erste Ergebnis hier, das beide Seiten der Barriere zugleich
benutzt. Ehrlich: Es ist eine Schranke, kein Ausschluss.
-/

namespace Collatz

private theorem titer_add_b : ∀ a b n, Titer (a + b) n = Titer b (Titer a n) := by
  intro a
  induction a with
  | zero => intro b n; simp [Titer]
  | succ a ih =>
    intro b n
    have e1 : Titer (a + 1 + b) n = Titer (a + b) (T n) := by
      rw [Nat.add_right_comm]; rfl
    have e2 : Titer (a + 1) n = Titer a (T n) := rfl
    rw [e1, e2, ih]

/-- Aus `x ≡ -1 (mod 2^r)` folgt: die ersten `r` Glieder der Bahn sind ungerade. -/
theorem neg_one_run : ∀ r x, x % 2 ^ r = 2 ^ r - 1 → ∀ j, j < r → Titer j x % 2 = 1 := by
  intro r
  induction r with
  | zero => intro x _ j hj; omega
  | succ r ih =>
    intro x hx j hj
    have h := neg_one_class r x hx
    cases j with
    | zero => exact h.1
    | succ j =>
      have e : Titer (j + 1) x = Titer j (T x) := rfl
      rw [e]
      exact ih (T x) h.2 j (by omega)

/-- **Satz 108.** Liegt ein Zyklusglied in der Klasse `-1 mod 2^r` (`r ≥ 1`), so gilt
`3^r · 2^O ≤ 2^r · 2^p`. -/
theorem cycle_neg_one_depth {n p : Nat} (hc : Titer p n = n) (hO : 1 ≤ oddsT p n)
    (i r : Nat) (hr : 1 ≤ r) (h : Titer i n % 2 ^ r = 2 ^ r - 1) :
    3 ^ r * 2 ^ oddsT p n ≤ 2 ^ r * 2 ^ p := by
  apply cycle_odd_run hc hO i r hr
  intro j hj
  rw [titer_add_b]
  exact neg_one_run r (Titer i n) h j hj

end Collatz
