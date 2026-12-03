import Collatz.CycleSmallProfile
import Collatz.CycleBracket

/-!
# Satz 155: Die zwei Restfälle liegen in einem engen Fenster

Nach Satz 154 bleiben für Zyklen mit höchstens 32 ungeraden Schritten nur zwei Formen:
`O = 29, p = 46` und `O = 32, p = 51`. Satz 155 zeigt: In beiden Fällen liegt **jedes** Glied
des Zyklus in einem engen Fenster, nicht nur das Minimum.
* `O = 29, p = 46`: alle Glieder in `[2^20, 5174656]`, also Verhältnis grösstes/kleinstes `< 5`.
* `O = 32, p = 51`: alle Glieder in `[2^20, 2436217]`, also Verhältnis `< 2.4`.

Die obere Schranke kommt aus der Zyklenklammer (Satz 124), die untere aus Satz 151.
Folge für das Paritätsmuster: Drei gerade Schritte hintereinander würden durch 8 teilen und das
Fenster verlassen. Also ist im Fall `O = 29` kein Glied durch 8 teilbar, und im Fall `O = 32`
ist kein Glied durch 4 teilbar (nie zwei gerade Schritte hintereinander).
-/

namespace Collatz

private theorem wn_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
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

/-- Untere Fensterschranke für jedes Glied. -/
theorem cycle_all_ge_pow20 {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hx3 : 3 ≤ x) : ∀ j, 1048576 ≤ Titer j x := by
  obtain ⟨i, hi, hmin, -, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, -⟩ := cycle_rot hc i
  have hx' : Titer (p - i) (Titer i x) = x := by
    rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
  have hm3 : 3 ≤ Titer i x := by
    rcases Nat.lt_or_ge (Titer i x) 3 with h | h
    · exfalso
      rcases Nat.lt_or_ge (Titer i x) 1 with h0 | h0
      · have h00 : Titer i x = 0 := by omega
        have : ∀ j, Titer j 0 = 0 := by
          intro j; induction j with
          | zero => rfl
          | succ j ih => show Titer j (T 0) = 0; exact ih
        rw [h00, this] at hx'; omega
      · have := wn_triv (p - i) (Titer i x) (by omega)
        rw [hx'] at this; omega
    · exact h
  have hB := cycle_member_ge_pow20 hp (by omega) hcm hm3
  intro j
  exact Nat.le_trans hB (hmin j)

private theorem wn_div {y j x : Nat} (hlow : ∀ k, 1048576 ≤ Titer k x) (hy : Titer j x = y) :
    y / 8 = Titer 3 y → 1048576 ≤ y / 8 := by
  intro h
  rw [h, ← hy, ← Titer_add]
  exact hlow (j + 3)

/-- **Satz 155: Enges Fenster in den Restfällen.** -/
theorem cycle_narrow_window {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hx3 : 3 ≤ x) (hO : oddsT p x ≤ 32) :
    (oddsT p x = 29 ∧ p = 46 ∧ ∀ j, 1048576 ≤ Titer j x ∧ Titer j x ≤ 5174656 ∧
        Titer j x % 8 ≠ 0) ∨
      (oddsT p x = 32 ∧ p = 51 ∧ ∀ j, 1048576 ≤ Titer j x ∧ Titer j x ≤ 2436217 ∧
        Titer j x % 4 ≠ 0) := by
  have hlow := cycle_all_ge_pow20 hp hx hc hx3
  have hlt := cycle_three_pow_lt hp hx hc
  have hd : 3 ^ oddsT p x + (2 ^ p - 3 ^ oddsT p x) = 2 ^ p := by omega
  obtain ⟨m, -, -, -, hcase⟩ := small_cycle_profile hp hx hc hx3 hO
  rcases hcase with ⟨hO29, hp46, -⟩ | ⟨hO32, hp51, -⟩
  · left
    refine ⟨hO29, hp46, ?_⟩
    intro j
    have hb := (cycle_bracket hc hd j).2
    rw [hO29, hp46] at hb
    have hup : Titer j x ≤ 5174656 := by
      have : (2 ^ 46 - 3 ^ 29) * Titer j x + 2 ^ 46 ≤ 3 ^ 29 * 2 ^ (46 - 29) := hb
      simp only [show (2:Nat) ^ 46 - 3 ^ 29 = 1738366812781 by decide,
        show (2:Nat) ^ 46 = 70368744177664 by decide,
        show (3:Nat) ^ 29 * 2 ^ (46 - 29) = 8995520821969944576 by decide] at this
      omega
    refine ⟨hlow j, hup, ?_⟩
    intro h8
    -- drei gerade Schritte
    have e1 : T (Titer j x) = Titer j x / 2 := by unfold T; rw [if_pos (by omega)]
    have e2 : T (Titer j x / 2) = Titer j x / 4 := by
      unfold T; rw [if_pos (by omega)]; omega
    have e3 : T (Titer j x / 4) = Titer j x / 8 := by
      unfold T; rw [if_pos (by omega)]; omega
    have h3 : Titer 3 (Titer j x) = Titer j x / 8 := by
      show T (T (T (Titer j x))) = Titer j x / 8
      rw [e1, e2, e3]
    have := wn_div hlow rfl h3.symm
    omega
  · right
    refine ⟨hO32, hp51, ?_⟩
    intro j
    have hb := (cycle_bracket hc hd j).2
    rw [hO32, hp51] at hb
    have hup : Titer j x ≤ 2436217 := by
      have : (2 ^ 51 - 3 ^ 32) * Titer j x + 2 ^ 51 ≤ 3 ^ 32 * 2 ^ (51 - 32) := hb
      simp only [show (2:Nat) ^ 51 - 3 ^ 32 = 398779624833407 by decide,
        show (2:Nat) ^ 51 = 2251799813685248 by decide,
        show (3:Nat) ^ 32 * 2 ^ (51 - 32) = 971516248772754014208 by decide] at this
      omega
    refine ⟨hlow j, hup, ?_⟩
    intro h4
    have e1 : T (Titer j x) = Titer j x / 2 := by unfold T; rw [if_pos (by omega)]
    have e2 : T (Titer j x / 2) = Titer j x / 4 := by
      unfold T; rw [if_pos (by omega)]; omega
    have h2 : Titer 2 (Titer j x) = Titer j x / 4 := by
      show T (T (Titer j x)) = Titer j x / 4
      rw [e1, e2]
    have := hlow (j + 2)
    rw [Titer_add, h2] at this
    omega

end Collatz
