import Collatz.CycleExtremes
import Collatz.DenseTree
import Collatz.CycleBelow44
import Collatz.CycleUpper
import Collatz.CycleUnique
import Collatz.CycleRatio

/-!
# Zyklen mit höchstens vier ungeraden Schritten sind trivial (für jede Länge `p`)

Idee: Man betrachtet nicht irgendein Glied, sondern das Zyklenminimum `m`. Es ist ungerade
(Satz 126 ff.) und nicht durch 3 teilbar (Satz 22). Aus der Zyklusgleichung
`m · (2^p − 3^O) = c` und der oberen Schranke `c · 2^O ≤ 2^p · (3^O − 2^O)` (Satz 94) folgt:

* Wäre `m ≥ 5`, dann `5 · (2^p − 3^O) · 2^O ≤ 2^p · (3^O − 2^O)`. Für `O ≤ 4` erzwingt das
  `2^p ≤ 432`, also `p ≤ 8`. Kurze Zyklen (`p ≤ 8`) liegen nach Satz 144 unter `2^p ≤ 256`
  und sind durch eine endliche Prüfung trivial.
* Also ist `m < 5`, ungerade und nicht durch 3 teilbar, das heisst `m = 1`. Ein Zyklus durch
  `1` ist der Zyklus `1 → 2 → 1`.

Die Teilbarkeitsbedingung „`m` ist nicht durch 3 teilbar" macht hier den Unterschied: Ohne
sie reicht das Argument nur bis `O ≤ 3`.
-/

namespace Collatz

private theorem fo_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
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

/-- Endliche Prüfung: Zyklen der Länge `1 ≤ p ≤ 8` mit Gliedern unter 256 sind trivial. -/
private theorem fo_small : ∀ p, p < 9 → 1 ≤ p → ∀ m, m < 256 → Titer p m = m → 1 ≤ m → m ≤ 2 := by
  decide +kernel

private theorem fo_pow_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

/-- Kern: Für `O ≤ 4` und `m ≥ 5` wäre `2^p ≤ 432`. -/
private theorem fo_core {P c m O : Nat} (hO : O ≤ 4) (hlt : 3 ^ O < P)
    (heq : m * (P - 3 ^ O) = c) (hU : c * 2 ^ O + P * 2 ^ O ≤ P * 3 ^ O) (hm : 5 ≤ m) :
    P ≤ 432 := by
  have h5 : 5 * (P - 3 ^ O) ≤ c := by rw [← heq]; exact Nat.mul_le_mul_right _ hm
  have h5' : 5 * (P - 3 ^ O) * 2 ^ O ≤ c * 2 ^ O := Nat.mul_le_mul_right _ h5
  rcases (show O = 0 ∨ O = 1 ∨ O = 2 ∨ O = 3 ∨ O = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.pow_zero, Nat.pow_succ, Nat.one_mul, Nat.mul_one] at hlt h5' hU ⊢ <;> omega

/-- **Satz 149: Zyklen mit höchstens vier ungeraden Schritten sind trivial.** Ist `x ≥ 1` ein
Glied eines Zyklus der Länge `p ≥ 1` mit `oddsT p x ≤ 4`, so ist `x = 1` oder `x = 2`. Das
gilt für jede Länge `p`. -/
theorem cycle_four_odds_trivial {x p : Nat} (hp : 0 < p) (hx : 0 < x)
    (hc : Titer p x = x) (hO : oddsT p x ≤ 4) : x = 1 ∨ x = 2 := by
  obtain ⟨i, hi, hmin, hodd, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, hom⟩ := cycle_rot hc i
  -- Abkürzungen
  have hm0 : 0 < Titer i x := by omega
  have hOm : oddsT p (Titer i x) ≤ 4 := by rw [hom]; exact hO
  have hO1 : 1 ≤ oddsT p (Titer i x) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    show 1 ≤ (if Titer i x % 2 = 1 then 1 else 0) + oddsT q (T (Titer i x))
    rw [if_pos hodd]; omega
  have h3 : Titer i x % 3 ≠ 0 := by
    have := Titer_mod_three p (Titer i x) hO1
    rw [hcm] at this; exact this
  have hlt := cycle_three_pow_lt hp hm0 hcm
  have heq := cycle_equation hcm
  have hU := cT_upper p (Titer i x)
  -- m = 1
  have hm1 : Titer i x = 1 := by
    rcases Nat.lt_or_ge (Titer i x) 5 with h | h
    · omega
    · exfalso
      have hP := fo_core hOm hlt heq hU h
      have hp8 : p < 9 := by
        rcases Nat.lt_or_ge p 9 with h' | h'
        · exact h'
        · have := fo_pow_le h'; simp only [Nat.pow_succ, Nat.pow_zero] at this; omega
      have hbelow := cycle_member_below_upto44 hp (by omega) hcm hm0
      have h256 : 2 ^ p ≤ 256 := by
        have := fo_pow_le (show p ≤ 8 by omega); simpa using this
      have := fo_small p hp8 hp (Titer i x) (by omega) hcm hm0
      omega
  -- x = T^(p−i)(m)
  have hx' : Titer (p - i) (Titer i x) = x := by
    rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
  rw [hm1] at hx'
  rw [← hx']
  exact fo_triv _ 1 (Or.inl rfl)

end Collatz
