import Collatz.CycleRun

/-!
# Satz 101: Fenster-Ungleichung für T-Zyklen

Sei `T^p(n) = n` ein Zyklus mit `O ≥ 1` ungeraden und `E = p − O` geraden Schritten.
Für **jedes** Fenster von `w` aufeinanderfolgenden Schritten im Zyklus, das `o` ungerade
Schritte enthält, gilt

  `3^o · 2^O ≤ 2^w · 2^p`,   d. h.   `3^o ≤ 2^(w + E)`,   also   `o · log₂ 3 ≤ w + E`.

Beweis: Entlang jeder Bahn gilt `2·T(x) ≥ 3x` bei ungeraden und `2·T(x) = x` bei geraden
Schritten, also `2^w · T^w(x) ≥ 3^o · x` (Wachstums-Lemma). Die Spreizung des Zyklus ist
nach Satz 99 höchstens `2^E`.

Das verallgemeinert Satz 100 (dort ist das Fenster ein reiner ungerader Lauf, `o = w`).
Für kurze Fenster ist das eine *lokale Dichteschranke*: in einem Fenster der Länge `w`
sind höchstens `(w + E)/log₂ 3 ≈ 0.63·(w + E)` Schritte ungerade.
-/

namespace Collatz

private theorem titer_add_w : ∀ a b n, Titer (a + b) n = Titer b (Titer a n) := by
  intro a
  induction a with
  | zero => intro b n; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b n
    rw [Nat.add_right_comm]
    show Titer (a + b) (T n) = Titer b (Titer a (T n))
    exact ih b (T n)

/-- Wachstums-Lemma: `3^o · x ≤ 2^w · T^w(x)` mit `o` = Anzahl ungerader Schritte. -/
theorem window_growth : ∀ w x, 3 ^ oddsT w x * x ≤ 2 ^ w * Titer w x := by
  intro w
  induction w with
  | zero => intro x; simp [Titer, oddsT]
  | succ w ih =>
    intro x
    have ih' := ih (T x)
    have e : Titer (w + 1) x = Titer w (T x) := rfl
    have eo : oddsT (w + 1) x = (if x % 2 = 1 then 1 else 0) + oddsT w (T x) := rfl
    rw [e, eo, Nat.pow_succ]
    by_cases hx : x % 2 = 1
    · rw [if_pos hx]
      have hT : 2 * T x = 3 * x + 1 := by
        unfold T; rw [if_neg (by omega)]; omega
      rw [Nat.add_comm 1, Nat.pow_succ]
      have h3 : 3 ^ oddsT w (T x) * 3 * x ≤ 3 ^ oddsT w (T x) * (2 * T x) := by
        rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; omega
      have h4 : 3 ^ oddsT w (T x) * (2 * T x) = 2 * (3 ^ oddsT w (T x) * T x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ oddsT w (T x)) 2, Nat.mul_assoc]
      have h5 := Nat.mul_le_mul_left 2 ih'
      have h6 : 2 * (2 ^ w * Titer w (T x)) = 2 ^ w * 2 * Titer w (T x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ w)]
      omega
    · rw [if_neg hx, Nat.zero_add]
      have hT : 2 * T x = x := by
        unfold T; rw [if_pos (by omega)]; omega
      have h3 : 3 ^ oddsT w (T x) * (2 * T x) = 2 * (3 ^ oddsT w (T x) * T x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ oddsT w (T x)) 2, Nat.mul_assoc]
      have h3' : 3 ^ oddsT w (T x) * x = 3 ^ oddsT w (T x) * (2 * T x) := by rw [hT]
      have h5 := Nat.mul_le_mul_left 2 ih'
      have h6 : 2 * (2 ^ w * Titer w (T x)) = 2 ^ w * 2 * Titer w (T x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ w)]
      omega

private theorem oddsT_zero_pt : ∀ k, oddsT k 0 = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (if 0 % 2 = 1 then 1 else 0) + oddsT k (T 0) = 0
    have : T 0 = 0 := by unfold T; simp
    rw [this, ih]; simp

/-- **Satz 101.** Ein Fenster von `w` Schritten ab Position `i` mit `o` ungeraden Schritten
erfüllt `3^o · 2^O ≤ 2^w · 2^p`, also `3^o ≤ 2^(w+E)`. -/
theorem cycle_window {n p : Nat} (hc : Titer p n = n) (hO : 1 ≤ oddsT p n) (i w : Nat) :
    3 ^ oddsT w (Titer i n) * 2 ^ oddsT p n ≤ 2 ^ w * 2 ^ p := by
  have hg := window_growth w (Titer i n)
  rw [← titer_add_w] at hg
  have hx : 1 ≤ Titer i n := by
    obtain ⟨_, ho⟩ := cycle_rot hc i
    cases h0 : Titer i n with
    | zero => rw [h0, oddsT_zero_pt] at ho; omega
    | succ m => omega
  have hR := cycle_ratio hc hO (i + w) i
  have h1 : 3 ^ oddsT w (Titer i n) * 2 ^ oddsT p n * Titer i n
      ≤ 2 ^ w * 2 ^ p * Titer i n := by
    have a1 : 3 ^ oddsT w (Titer i n) * 2 ^ oddsT p n * Titer i n
        = 2 ^ oddsT p n * (3 ^ oddsT w (Titer i n) * Titer i n) := by
      rw [Nat.mul_comm (3 ^ oddsT w (Titer i n)), Nat.mul_assoc]
    have a2 := Nat.mul_le_mul_left (2 ^ oddsT p n) hg
    have a3 : 2 ^ oddsT p n * (2 ^ w * Titer (i + w) n)
        = 2 ^ w * (2 ^ oddsT p n * Titer (i + w) n) := by
      rw [Nat.mul_left_comm]
    have a4 := Nat.mul_le_mul_left (2 ^ w) hR
    have a5 : 2 ^ w * (2 ^ p * Titer i n) = 2 ^ w * 2 ^ p * Titer i n := by
      rw [Nat.mul_assoc]
    rw [a1]; exact Nat.le_trans a2 (by rw [a3, ← a5]; exact a4)
  exact Nat.le_of_mul_le_mul_right h1 hx

end Collatz
