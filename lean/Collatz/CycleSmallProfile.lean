import Collatz.CycleLengthRigid

/-!
# Satz 154: Steckbrief der verbleibenden Zyklen mit höchstens 32 ungeraden Schritten

Aus den Sätzen 151 bis 153 zusammen folgt ein vollständiger Steckbrief. Hat ein Zyklus ein
Glied `x ≥ 3` und höchstens 32 ungerade Schritte, dann gilt genau einer der zwei Fälle:
* `O = 29`, Länge `p = 46`, und das Minimum liegt in `[2^20, 5174656]`;
* `O = 32`, Länge `p = 51`, und das Minimum liegt in `[2^20, 2436217]`.

Warum: `O ≤ 28` ist durch Satz 151 ausgeschlossen. Für `O = 30, 31` greift das
Übertragungsprinzip (Satz 152) schon mit `B = 2^20`. Für `O = 29, 32` erzwingt die Längenstarrheit
(Satz 153) die kürzeste Länge `p = 46` bzw. `p = 51`, und die Böhm–Sontacchi-Schranke liefert dann
eine explizite obere Schranke für das Minimum. Die Fälle 29 und 32 sind genau die Stellen, an
denen `2^q` besonders nahe über `3^O` liegt (`2^46 ≈ 1.025 · 3^29`, `2^51 ≈ 1.21 · 3^32`).
-/

namespace Collatz

private theorem sp_bound {m c P A W U : Nat} (heq : m * (P - A) = c)
    (hU : c * W + P * W ≤ P * A) (hchk : P * A < (U + 1) * (P - A) * W + P * W) : m ≤ U := by
  rcases Nat.lt_or_ge U m with h | h
  · exfalso
    have h1 : (U + 1) * (P - A) ≤ m * (P - A) := Nat.mul_le_mul_right _ h
    have h2 : (U + 1) * (P - A) * W ≤ c * W := by rw [← heq]; exact Nat.mul_le_mul_right _ h1
    omega
  · exact h

private theorem sp_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
  intro j
  induction j with
  | zero => intro n h; exact h
  | succ j ih =>
    intro n h
    show Titer j (T n) = 1 ∨ Titer j (T n) = 2
    apply ih
    rcases h with rfl | rfl
    · right; rfl
    · left; rfl

/-- Länge aus `3^O < 2^p < 2·3^O` und konkreten Nachbarpotenzen. -/
private theorem sp_len {p A L : Nat} (h1 : A < 2 ^ p) (h2 : 2 ^ p < 2 * A)
    (hlo : 2 ^ (L - 1) ≤ A) (hhi : 2 * A ≤ 2 ^ (L + 1)) (hL : 1 ≤ L) : p = L := by
  rcases Nat.lt_or_ge p L with h | h
  · exfalso
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p ≤ L - 1 by omega)
    omega
  · rcases Nat.lt_or_ge L p with h' | h'
    · exfalso
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show L + 1 ≤ p by omega)
      omega
    · omega

/-- **Satz 154: Steckbrief der Zyklen mit `O ≤ 32`.** -/
theorem small_cycle_profile {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hx3 : 3 ≤ x) (hO : oddsT p x ≤ 32) :
    ∃ m, 1048576 ≤ m ∧ Titer p m = m ∧ (∀ j, m ≤ Titer j m) ∧
      ((oddsT p x = 29 ∧ p = 46 ∧ m ≤ 5174656) ∨ (oddsT p x = 32 ∧ p = 51 ∧ m ≤ 2436217)) := by
  -- O ≤ 28 ausgeschlossen
  have hO29 : 29 ≤ oddsT p x := by
    rcases Nat.lt_or_ge (oddsT p x) 29 with h | h
    · exfalso
      rcases cycle_odds_le28_trivial hp hx hc (by omega) with h1 | h1 <;> omega
    · exact h
  -- O = 30, 31 ausgeschlossen durch das Übertragungsprinzip
  have hO' : oddsT p x = 29 ∨ oddsT p x = 32 := by
    rcases (show oddsT p x = 29 ∨ oddsT p x = 30 ∨ oddsT p x = 31 ∨ oddsT p x = 32 by omega)
      with h | h | h | h
    · exact Or.inl h
    · exfalso
      rcases cycle_trivial_of_descent (q := 48) descent_below_pow20 (by decide) (by decide)
        (by decide) hp hx hc h with h1 | h1 <;> omega
    · exfalso
      rcases cycle_trivial_of_descent (q := 50) descent_below_pow20 (by decide) (by decide)
        (by decide) hp hx hc h with h1 | h1 <;> omega
    · exact Or.inr h
  -- Längenstarrheit
  have hrig := cycle_length_rigid_le32 hp hx hc hx3 hO
  have hlt := cycle_three_pow_lt hp hx hc
  -- Minimum
  obtain ⟨i, hi, hmin, -, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, hom⟩ := cycle_rot hc i
  have hminm : ∀ j, Titer i x ≤ Titer j (Titer i x) := by
    intro j; rw [← Titer_add]; exact hmin (i + j)
  have hm0 : 0 < Titer i x := by
    rcases Nat.eq_zero_or_pos (Titer i x) with h | h
    · exfalso
      have hx' : Titer (p - i) (Titer i x) = x := by
        rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
      rw [h] at hx'
      have : ∀ j, Titer j 0 = 0 := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => show Titer j (T 0) = 0; exact ih
      rw [this] at hx'; omega
    · exact h
  have hm3 : 3 ≤ Titer i x := by
    rcases Nat.lt_or_ge (Titer i x) 3 with h | h
    · exfalso
      have hx' : Titer (p - i) (Titer i x) = x := by
        rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
      have := sp_triv (p - i) (Titer i x) (by omega)
      rw [hx'] at this; omega
    · exact h
  have hB := cycle_member_ge_pow20 hp hm0 hcm hm3
  have heq := cycle_equation hcm
  have hU := cT_upper p (Titer i x)
  rw [hom] at heq hU
  refine ⟨Titer i x, hB, hcm, hminm, ?_⟩
  rcases hO' with h | h
  · rw [h] at hrig hlt heq hU
    have hp46 : p = 46 := sp_len hlt hrig (by decide) (by decide) (by decide)
    rw [hp46] at heq hU
    exact Or.inl ⟨h, hp46, sp_bound heq hU (by decide)⟩
  · rw [h] at hrig hlt heq hU
    have hp51 : p = 51 := sp_len hlt hrig (by decide) (by decide) (by decide)
    rw [hp51] at heq hU
    exact Or.inr ⟨h, hp51, sp_bound heq hU (by decide)⟩

end Collatz
