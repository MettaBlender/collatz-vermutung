import Collatz.CycleUnique
import Collatz.Mixing
import Collatz.Counterexample

/-!
# Die Perioden eines Zyklus sind genau die Perioden seines Paritätsworts

Ist `x ≥ 1` ein Startpunkt mit `T^p(x) = x`, dann ist für jedes `d ≤ p` der Punkt
`y = T^d(x)` wieder ein Startpunkt eines Zyklus der Länge `p`, und sein Paritätswort ist
das Wort von `x`, um `d` Stellen zyklisch verschoben. Nach Böhm–Sontacchi (Satz 24)
legt das Wort den Startpunkt fest. Also gilt

  `T^d(x) = x`  genau dann, wenn das Wort von `x` unter Verschiebung um `d` gleich bleibt.

Die Zyklenstruktur (welche Teilperioden es gibt, wie viele verschiedene Glieder der
Zyklus hat) ist damit rein kombinatorisch am Paritätswort ablesbar. Insbesondere hat ein
Zyklus, dessen Wort von keiner echten Verschiebung festgehalten wird, die exakte
Minimalperiode `p`.
-/

namespace Collatz

/-- Zyklische Verschiebung eines Worts um `d` Stellen nach links. -/
def wordRot (d : Nat) (v : List Bool) : List Bool := v.drop d ++ v.take d

/-- Das Wort des verschobenen Startpunkts ist das verschobene Wort. -/
theorem parVec_rot_of_cycle {x p d : Nat} (hc : Titer p x = x) (hd : d ≤ p) :
    Titer p (Titer d x) = Titer d x ∧
      parVec p (Titer d x) = wordRot d (parVec p x) := by
  have hpd : p = d + (p - d) := by omega
  have hy : Titer p (Titer d x) = Titer d x := by
    rw [← Titer_add, Nat.add_comm, Titer_add, hc]
  have hback : Titer (p - d) (Titer d x) = x := by
    rw [← Titer_add, ← hpd, hc]
  refine ⟨hy, ?_⟩
  have e1 : parVec p x = parVec d x ++ parVec (p - d) (Titer d x) := by
    rw [← parVec_add, ← hpd]
  have e2 : parVec p (Titer d x) =
      parVec (p - d) (Titer d x) ++ parVec d (Titer (p - d) (Titer d x)) := by
    rw [← parVec_add]; congr 1; omega
  rw [e2, hback, e1, wordRot]
  have hl : (parVec d x).length = d := parVec_length d x
  rw [List.drop_left' hl, List.take_left' hl]

/-- Wie `odds_cT_of_parVec`, aber ohne `simp` (axiomsparsam). -/
private theorem pw_odds_cT : ∀ k n m, parVec k n = parVec k m →
    oddsT k n = oddsT k m ∧ cT k n = cT k m := by
  intro k
  induction k with
  | zero => intro n m _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro n m h
    have h' := List.cons.inj h
    obtain ⟨ho, hc⟩ := ih (T n) (T m) h'.2
    have hpar : n % 2 = m % 2 := by
      have hb := h'.1
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> rw [hn, hm] at hb ⊢ <;>
        first | rfl | exact absurd hb (by decide)
    show (if n % 2 = 1 then 1 else 0) + oddsT k (T n) =
        (if m % 2 = 1 then 1 else 0) + oddsT k (T m) ∧
      (if n % 2 = 1 then 3 ^ oddsT k (T n) else 0) + 2 * cT k (T n) =
        (if m % 2 = 1 then 3 ^ oddsT k (T m) else 0) + 2 * cT k (T m)
    rw [hpar, ho, hc]
    exact ⟨rfl, rfl⟩

/-- Böhm–Sontacchi (Satz 24) ohne `Classical.choice`. -/
private theorem pw_unique {n m p : Nat} (hp : 0 < p) (hn : 0 < n)
    (hcn : Titer p n = n) (hcm : Titer p m = m) (hv : parVec p n = parVec p m) : n = m := by
  obtain ⟨ho, hc⟩ := pw_odds_cT p n m hv
  have en := cycle_equation hcn
  have em := cycle_equation hcm
  have hlt := cycle_three_pow_lt hp hn hcn
  rw [ho, hc] at en
  rw [ho] at hlt
  have he : n * (2 ^ p - 3 ^ oddsT p m) = m * (2 ^ p - 3 ^ oddsT p m) := by rw [en, em]
  exact Nat.eq_of_mul_eq_mul_right (by omega) he

/-- **Satz 145: Die Perioden eines Zyklus sind genau die Perioden seines Paritätsworts.**
Für einen Zyklus-Startpunkt `x ≥ 1` der Länge `p` und jedes `d ≤ p` gilt
`T^d(x) = x` genau dann, wenn das Paritätswort der Länge `p` unter Verschiebung um `d`
unverändert bleibt. -/
theorem cycle_period_iff_word {x p d : Nat} (hp : 0 < p) (hx : 0 < x)
    (hc : Titer p x = x) (hd : d ≤ p) :
    Titer d x = x ↔ wordRot d (parVec p x) = parVec p x := by
  obtain ⟨hy, hv⟩ := parVec_rot_of_cycle hc hd
  constructor
  · intro h
    rw [← hv, h]
  · intro h
    rw [h] at hv
    exact (pw_unique hp hx hc hy hv.symm).symm

/-- **Folgerung: Exakte Minimalperiode.** Wird das Paritätswort eines Zyklus von keiner
echten Verschiebung festgehalten, dann kehrt die Folge vor `p` Schritten nie zurück. -/
theorem cycle_exact_period {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hprim : ∀ d, 0 < d → d < p → wordRot d (parVec p x) ≠ parVec p x) :
    ∀ d, 0 < d → d < p → Titer d x ≠ x := by
  intro d h0 hlt he
  exact hprim d h0 hlt ((cycle_period_iff_word hp hx hc (Nat.le_of_lt hlt)).mp he)

/-- Beispiel: Der triviale Zyklus, viermal durchlaufen, hat das Wort `[t, f, t, f]`, das
die Verschiebung um 2 festhält. Also ist `T^2(1) = 1`. -/
example : wordRot 2 (parVec 4 1) = parVec 4 1 := by decide

end Collatz
