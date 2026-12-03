import Collatz.CycleTransfer

/-!
# Satz 153: Längenstarrheit — grosse Zyklenglieder erzwingen die kürzeste Länge

Hat ein Zyklus der Länge `p` genau `O` ungerade Schritte, so ist stets `3^O < 2^p`. Satz 153 sagt:
Ist irgendein Glied `x` des Zyklus mindestens `2 · (3/2)^O` (genauer `2 · 3^O ≤ x · 2^O`), dann
gilt sogar `2^p < 2 · 3^O`. Die Länge `p` ist dann also die *kleinstmögliche*: der eindeutige
Exponent mit `3^O < 2^p < 2 · 3^O`.

Beweis ohne Rechnung: Aus Zyklengleichung und Böhm–Sontacchi-Schranke (für das Glied `x`) folgt
`x · (2^p − 3^O) · 2^O < 2^p · 3^O`. Wäre `2^p ≥ 2 · 3^O`, so `2^p − 3^O ≥ 2^p / 2`, also
`x · 2^O < 2 · 3^O`.

Zusammen mit Satz 151 (jedes Glied eines nichttrivialen Zyklus ist `≥ 2^20`) folgt: Ein
nichttrivialer Zyklus mit `O ≤ 32` ungeraden Schritten hätte die kürzeste mögliche Länge.
-/

namespace Collatz

private theorem lr_core {x P A W : Nat} (hW : 0 < W) (hlt : A < P)
    (h : x * (P - A) * W + P * W ≤ P * A) (hx : 2 * A ≤ x * W) : P < 2 * A := by
  rcases Nat.lt_or_ge P (2 * A) with h' | h'
  · exact h'
  · exfalso
    have hPW : 0 < P * W := Nat.mul_pos (by omega) hW
    -- 2·(P−A) ≥ P, also x·P·W ≤ 2·x·(P−A)·W
    have e1 : x * P * W ≤ 2 * (x * (P - A) * W) := by
      have : P ≤ 2 * (P - A) := by omega
      have := Nat.mul_le_mul_left (x * W) this
      rw [Nat.mul_right_comm x P W]
      calc x * W * P ≤ x * W * (2 * (P - A)) := this
        _ = 2 * (x * (P - A) * W) := by
          rw [Nat.mul_left_comm, Nat.mul_right_comm x W (P - A)]
    have e2 : 2 * A * P ≤ x * W * P := Nat.mul_le_mul_right _ hx
    have e3 : x * W * P = x * P * W := Nat.mul_right_comm x W P
    have e4 : 2 * A * P = 2 * (P * A) := by rw [Nat.mul_assoc, Nat.mul_comm A P]
    generalize x * (P - A) * W = u1 at *
    generalize x * P * W = u2 at *
    generalize x * W * P = u3 at *
    generalize 2 * A * P = u4 at *
    generalize P * W = u5 at *
    generalize P * A = u6 at *
    omega

/-- **Satz 153 (Längenstarrheit).** -/
theorem cycle_length_rigid {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hbig : 2 * 3 ^ oddsT p x ≤ x * 2 ^ oddsT p x) : 2 ^ p < 2 * 3 ^ oddsT p x := by
  have hlt := cycle_three_pow_lt hp hx hc
  have heq := cycle_equation hc
  have hU := cT_upper p x
  have h : x * (2 ^ p - 3 ^ oddsT p x) * 2 ^ oddsT p x + 2 ^ p * 2 ^ oddsT p x ≤
      2 ^ p * 3 ^ oddsT p x := by rw [heq]; exact hU
  exact lr_core (Nat.two_pow_pos _) hlt h hbig

private theorem lr_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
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

/-- Jedes Glied eines Zyklus mit einem Glied `≥ 3` ist mindestens `2^20` (aus Satz 151). -/
theorem cycle_member_ge_pow20 {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hx3 : 3 ≤ x) : 1048576 ≤ x := by
  obtain ⟨i, hi, hmin, hodd, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, -⟩ := cycle_rot hc i
  have hminm : ∀ j, Titer i x ≤ Titer j (Titer i x) := by
    intro j; rw [← Titer_add]; exact hmin (i + j)
  have hle : Titer i x ≤ x := by
    have := hmin p; rw [hc] at this; exact this
  rcases Nat.lt_or_ge (Titer i x) 2 with h | h
  · exfalso
    have h1 : Titer i x = 1 := by omega
    have hx' : Titer (p - i) (Titer i x) = x := by
      rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
    rw [h1] at hx'
    have := lr_triv (p - i) 1 (Or.inl rfl)
    rw [hx'] at this
    omega
  · exact Nat.le_trans (cycle_min_ge_pow20 h hminm) hle

def lrOk : Nat → Bool
  | 0 => Nat.ble (2 * 3 ^ 0) (1048576 * 2 ^ 0)
  | n + 1 => Nat.ble (2 * 3 ^ (n + 1)) (1048576 * 2 ^ (n + 1)) && lrOk n

theorem lrOk32 : lrOk 32 = true := by decide +kernel

private theorem lr_chk_aux : ∀ n, lrOk n = true → ∀ O, O ≤ n → 2 * 3 ^ O ≤ 1048576 * 2 ^ O := by
  intro n
  induction n with
  | zero => intro h O hO; rw [show O = 0 by omega]; exact Nat.le_of_ble_eq_true h
  | succ n ih =>
    intro h O hO
    have h' := Bool.and_eq_true_iff.mp (show (Nat.ble (2 * 3 ^ (n + 1)) (1048576 * 2 ^ (n + 1))
      && lrOk n) = true from h)
    rcases Nat.lt_or_ge O (n + 1) with hl | hg
    · exact ih h'.2 O (by omega)
    · rw [show O = n + 1 by omega]; exact Nat.le_of_ble_eq_true h'.1

private theorem lr_chk (O : Nat) (hO : O ≤ 32) : 2 * 3 ^ O ≤ 1048576 * 2 ^ O :=
  lr_chk_aux 32 lrOk32 O hO

/-- Ein nichttrivialer Zyklus mit `O ≤ 32` ungeraden Schritten hätte die kürzeste Länge. -/
theorem cycle_length_rigid_le32 {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hx3 : 3 ≤ x) (hO : oddsT p x ≤ 32) : 2 ^ p < 2 * 3 ^ oddsT p x := by
  apply cycle_length_rigid hp hx hc
  have hB := cycle_member_ge_pow20 hp hx hc hx3
  have hchk : 2 * 3 ^ oddsT p x ≤ 1048576 * 2 ^ oddsT p x := lr_chk _ hO
  exact Nat.le_trans hchk (Nat.mul_le_mul_right _ hB)

end Collatz
