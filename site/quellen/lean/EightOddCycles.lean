import Collatz.FourOddCycles
import Collatz.CycleMinMod128

/-!
# Zyklen mit höchstens acht ungeraden Schritten sind trivial (für jede Länge `p`)

Verschärfung von Satz 149. Ein nichttriviales Zyklenminimum `m ≥ 2` liegt modulo 32 in den
Klassen 7, 15, 27, 31 und modulo 128 nicht in 7, 15, 59 (Satz 131), und es ist nicht durch 3
teilbar (Satz 22). Die kleinste Zahl mit all dem ist `31`. Mit `m ≥ 31` statt `m ≥ 5` liefert
die Böhm–Sontacchi-Schranke für `O ≤ 8` nun `2^p ≤ 31924`, also `p ≤ 14`. Zyklen der Länge
`p ≤ 14` liegen nach Satz 144 unter `2^p ≤ 16384` und werden endlich geprüft. Also ist `m = 1`.

Ab `O = 9` reicht `m ≥ 31` nicht mehr, weil `3^9 − 2^9 > 31 · 2^9`.
-/

namespace Collatz

/-- Prüft `T^p(a + k) ≠ a + k` oder `a + k ≤ 2` für alle `k < len`. -/
def cycChk (p a : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => ((!(Nat.beq (Titer p (a + k)) (a + k))) || Nat.ble (a + k) 2) && cycChk p a k

theorem cycChk_sound {p a : Nat} : ∀ len, cycChk p a len = true →
    ∀ k, k < len → Titer p (a + k) = a + k → a + k ≤ 2 := by
  intro len
  induction len with
  | zero => intro _ k hk; omega
  | succ len ih =>
    intro h k hk hc
    have h' : (((!(Nat.beq (Titer p (a + len)) (a + len))) || Nat.ble (a + len) 2) = true) ∧
        cycChk p a len = true := by
      have : (((!(Nat.beq (Titer p (a + len)) (a + len))) || Nat.ble (a + len) 2) &&
        cycChk p a len) = true := h
      exact Bool.and_eq_true_iff.mp this
    rcases Nat.lt_or_ge k len with hlt | hge
    · exact ih h'.2 k hlt hc
    · have hk' : k = len := by omega
      subst hk'
      rcases Bool.or_eq_true_iff.mp h'.1 with h1 | h1
      · have hb : Nat.beq (Titer p (a + k)) (a + k) = false := by
          cases hq : Nat.beq (Titer p (a + k)) (a + k)
          · rfl
          · rw [hq] at h1; exact absurd h1 (by decide)
        exact absurd hc (Nat.ne_of_beq_eq_false hb)
      · exact Nat.le_of_ble_eq_true h1

theorem cycChk_append {p a : Nat} (l1 : Nat) : ∀ l2, cycChk p a l1 = true →
    cycChk p (a + l1) l2 = true → cycChk p a (l1 + l2) = true := by
  intro l2
  induction l2 with
  | zero => intro h _; exact h
  | succ l2 ih =>
    intro h1 h2
    have h2' := Bool.and_eq_true_iff.mp (show (((!(Nat.beq (Titer p (a + l1 + l2)) (a + l1 + l2)))
      || Nat.ble (a + l1 + l2) 2) && cycChk p (a + l1) l2) = true from h2)
    show (((!(Nat.beq (Titer p (a + (l1 + l2))) (a + (l1 + l2)))) || Nat.ble (a + (l1 + l2)) 2)
      && cycChk p a (l1 + l2)) = true
    rw [← Nat.add_assoc]
    exact Bool.and_eq_true_iff.mpr ⟨h2'.1, ih h1 h2'.2⟩

theorem cc1 : cycChk 1 0 2 = true := by decide +kernel
theorem cc2 : cycChk 2 0 4 = true := by decide +kernel
theorem cc3 : cycChk 3 0 8 = true := by decide +kernel
theorem cc4 : cycChk 4 0 16 = true := by decide +kernel
theorem cc5 : cycChk 5 0 32 = true := by decide +kernel
theorem cc6 : cycChk 6 0 64 = true := by decide +kernel
theorem cc7 : cycChk 7 0 128 = true := by decide +kernel
theorem cc8 : cycChk 8 0 256 = true := by decide +kernel
theorem cc9 : cycChk 9 0 512 = true := by decide +kernel
theorem cc10 : cycChk 10 0 1024 = true := by decide +kernel
theorem cc11 : cycChk 11 0 2048 = true := by decide +kernel
theorem cc12 : cycChk 12 0 4096 = true := by decide +kernel
theorem cc13a : cycChk 13 0 4096 = true := by decide +kernel
theorem cc13b : cycChk 13 4096 4096 = true := by decide +kernel
theorem cc14a : cycChk 14 0 4096 = true := by decide +kernel
theorem cc14b : cycChk 14 4096 4096 = true := by decide +kernel
theorem cc14c : cycChk 14 8192 4096 = true := by decide +kernel
theorem cc14d : cycChk 14 12288 4096 = true := by decide +kernel

theorem cc13 : cycChk 13 0 8192 = true := cycChk_append 4096 4096 cc13a cc13b
theorem cc14 : cycChk 14 0 16384 = true :=
  cycChk_append 12288 4096
    (cycChk_append 8192 4096 (cycChk_append 4096 4096 cc14a cc14b) cc14c) cc14d

/-- **Kurze Zyklen sind trivial:** Für `1 ≤ p ≤ 14` und `m < 2^p` mit `T^p(m) = m` ist `m ≤ 2`. -/
theorem short_cycles_trivial {p m : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 14) (hm : m < 2 ^ p)
    (hc : Titer p m = m) : m ≤ 2 := by
  have key : ∀ len, cycChk p 0 len = true → m < len → m ≤ 2 := fun len h hl => by
    have := cycChk_sound len h m hl (by rw [Nat.zero_add]; exact hc)
    rwa [Nat.zero_add] at this
  rcases (show p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
      p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key _ cc1 hm
  · exact key _ cc2 hm
  · exact key _ cc3 hm
  · exact key _ cc4 hm
  · exact key _ cc5 hm
  · exact key _ cc6 hm
  · exact key _ cc7 hm
  · exact key _ cc8 hm
  · exact key _ cc9 hm
  · exact key _ cc10 hm
  · exact key _ cc11 hm
  · exact key _ cc12 hm
  · exact key _ cc13 hm
  · exact key _ cc14 hm

private theorem eo_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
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

/-- Kern: Für `O ≤ 8` und `m ≥ 31` wäre `2^p ≤ 31924`. -/
private theorem eo_core {P c m O : Nat} (hO : O ≤ 8) (hlt : 3 ^ O < P)
    (heq : m * (P - 3 ^ O) = c) (hU : c * 2 ^ O + P * 2 ^ O ≤ P * 3 ^ O) (hm : 31 ≤ m) :
    P ≤ 31924 := by
  have h5 : 31 * (P - 3 ^ O) ≤ c := by rw [← heq]; exact Nat.mul_le_mul_right _ hm
  have h5' : 31 * (P - 3 ^ O) * 2 ^ O ≤ c * 2 ^ O := Nat.mul_le_mul_right _ h5
  rcases (show O = 0 ∨ O = 1 ∨ O = 2 ∨ O = 3 ∨ O = 4 ∨ O = 5 ∨ O = 6 ∨ O = 7 ∨ O = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.pow_zero, Nat.pow_succ, Nat.one_mul, Nat.mul_one] at hlt h5' hU ⊢ <;> omega

/-- **Satz 150: Zyklen mit höchstens acht ungeraden Schritten sind trivial.** Ist `x ≥ 1` ein
Glied eines Zyklus der Länge `p ≥ 1` mit `oddsT p x ≤ 8`, so ist `x = 1` oder `x = 2`. -/
theorem cycle_eight_odds_trivial {x p : Nat} (hp : 0 < p) (hx : 0 < x)
    (hc : Titer p x = x) (hO : oddsT p x ≤ 8) : x = 1 ∨ x = 2 := by
  obtain ⟨i, hi, hmin, hodd, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, hom⟩ := cycle_rot hc i
  have hm0 : 0 < Titer i x := by omega
  have hOm : oddsT p (Titer i x) ≤ 8 := by rw [hom]; exact hO
  have hO1 : 1 ≤ oddsT p (Titer i x) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    show 1 ≤ (if Titer i x % 2 = 1 then 1 else 0) + oddsT q (T (Titer i x))
    rw [if_pos hodd]; omega
  have h3 : Titer i x % 3 ≠ 0 := by
    have := Titer_mod_three p (Titer i x) hO1
    rw [hcm] at this; exact this
  have hminm : ∀ j, Titer i x ≤ Titer j (Titer i x) := by
    intro j; rw [← Titer_add]; exact hmin (i + j)
  have hm1 : Titer i x = 1 := by
    rcases Nat.lt_or_ge (Titer i x) 2 with h | h
    · omega
    · exfalso
      obtain ⟨r7, r15, r59, r32⟩ := cycle_min_mod128 h hminm
      have h31 : 31 ≤ Titer i x := by omega
      have hP := eo_core hOm (cycle_three_pow_lt hp hm0 hcm) (cycle_equation hcm)
        (cT_upper p (Titer i x)) h31
      have hp14 : p ≤ 14 := by
        rcases Nat.lt_or_ge p 15 with h' | h'
        · omega
        · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h'
          simp only [Nat.pow_succ, Nat.pow_zero] at this; omega
      have hbelow := cycle_member_below_upto44 hp (by omega) hcm hm0
      have := short_cycles_trivial hp hp14 hbelow hcm
      omega
  have hx' : Titer (p - i) (Titer i x) = x := by
    rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
  rw [hm1] at hx'
  rw [← hx']
  exact eo_triv _ 1 (Or.inl rfl)

end Collatz
