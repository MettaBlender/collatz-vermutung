import Collatz.CycleRatio

/-!
# Satz 100: Ungerade Läufe in einem T-Zyklus sind durch `E` beschränkt

Sei `T^p(n) = n` ein Zyklus mit `O ≥ 1` ungeraden und `E = p − O` geraden Schritten.
Folgen im Zyklus `r` ungerade Elemente direkt aufeinander (ein ungerader Lauf der Länge `r`),
so gilt

  `3^r · 2^O ≤ 2^r · 2^p`,   d. h.   `(3/2)^r ≤ 2^E`,   also   `r ≤ E / log₂(3/2) ≈ 1.71·E`.

Beweis: Auf einem ungeraden Lauf ist `2·T(x) = 3x + 1 ≥ 3x`, also wächst das Element
nach `r` Schritten mindestens um den Faktor `(3/2)^r`. Die Spreizung eines Zyklus ist
nach Satz 99 aber höchstens `2^E`.

Kein Lauf ungerader Schritte kann also länger sein als etwa `1.71`-mal die Anzahl
*aller* geraden Schritte des Zyklus.
-/

namespace Collatz

private theorem titer_add_r : ∀ a b n, Titer (a + b) n = Titer b (Titer a n) := by
  intro a
  induction a with
  | zero => intro b n; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b n
    rw [Nat.add_right_comm]
    show Titer (a + b) (T n) = Titer b (Titer a (T n))
    exact ih b (T n)

/-- Auf einem ungeraden Lauf der Länge `r` wächst das Element mindestens um `(3/2)^r`. -/
theorem odd_run_growth : ∀ r x, (∀ j, j < r → Titer j x % 2 = 1) →
    3 ^ r * x ≤ 2 ^ r * Titer r x := by
  intro r
  induction r with
  | zero => intro x _; simp [Titer]
  | succ r ih =>
    intro x h
    have hx : x % 2 = 1 := h 0 (Nat.succ_pos r)
    have hT : 2 * T x = 3 * x + 1 := by
      unfold T; rw [if_neg (by omega)]; omega
    have h' : ∀ j, j < r → Titer j (T x) % 2 = 1 := by
      intro j hj; exact h (j + 1) (by omega)
    have ih' := ih (T x) h'
    have e : Titer (r + 1) x = Titer r (T x) := rfl
    rw [e, Nat.pow_succ, Nat.pow_succ]
    have h3 : 3 ^ r * 3 * x ≤ 3 ^ r * (2 * T x) := by
      rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; omega
    have h4 : 3 ^ r * (2 * T x) = 2 * (3 ^ r * T x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ r) 2, Nat.mul_assoc]
    have h5 : 2 * (3 ^ r * T x) ≤ 2 * (2 ^ r * Titer r (T x)) := Nat.mul_le_mul_left 2 ih'
    have h6 : 2 * (2 ^ r * Titer r (T x)) = 2 ^ r * 2 * Titer r (T x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ r)]
    omega

/-- **Satz 100.** Ein ungerader Lauf der Länge `r` in einem Zyklus erfüllt
`3^r · 2^O ≤ 2^r · 2^p`, also `(3/2)^r ≤ 2^E`. -/
theorem cycle_odd_run {n p : Nat} (hc : Titer p n = n) (hO : 1 ≤ oddsT p n) (i r : Nat)
    (hr : 1 ≤ r) (hrun : ∀ j, j < r → Titer (i + j) n % 2 = 1) :
    3 ^ r * 2 ^ oddsT p n ≤ 2 ^ r * 2 ^ p := by
  have hrun' : ∀ j, j < r → Titer j (Titer i n) % 2 = 1 := by
    intro j hj; rw [← titer_add_r]; exact hrun j hj
  have hg := odd_run_growth r (Titer i n) hrun'
  rw [← titer_add_r] at hg
  have hx : 1 ≤ Titer i n := by
    have := hrun 0 hr; rw [Nat.add_zero] at this; omega
  have hR := cycle_ratio hc hO (i + r) i
  -- 3^r·2^O·x ≤ 2^O·2^r·y ≤ 2^r·2^p·x
  have h1 : 3 ^ r * 2 ^ oddsT p n * Titer i n ≤ 2 ^ r * 2 ^ p * Titer i n := by
    have a1 : 3 ^ r * 2 ^ oddsT p n * Titer i n = 2 ^ oddsT p n * (3 ^ r * Titer i n) := by
      rw [Nat.mul_comm (3 ^ r), Nat.mul_assoc]
    have a2 : 2 ^ oddsT p n * (3 ^ r * Titer i n) ≤ 2 ^ oddsT p n * (2 ^ r * Titer (i + r) n) :=
      Nat.mul_le_mul_left _ hg
    have a3 : 2 ^ oddsT p n * (2 ^ r * Titer (i + r) n) = 2 ^ r * (2 ^ oddsT p n * Titer (i + r) n) := by
      rw [Nat.mul_left_comm]
    have a4 : 2 ^ r * (2 ^ oddsT p n * Titer (i + r) n) ≤ 2 ^ r * (2 ^ p * Titer i n) :=
      Nat.mul_le_mul_left _ hR
    have a5 : 2 ^ r * (2 ^ p * Titer i n) = 2 ^ r * 2 ^ p * Titer i n := by
      rw [Nat.mul_assoc]
    rw [a1]; exact Nat.le_trans a2 (by rw [a3, ← a5]; exact a4)
  exact Nat.le_of_mul_le_mul_right h1 hx

end Collatz
