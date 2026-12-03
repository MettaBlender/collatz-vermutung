import Collatz.EightOddCycles
import Collatz.CycleMinChunk0
import Collatz.CycleMinChunk1
import Collatz.CycleMinChunk2
import Collatz.CycleMinChunk3
import Collatz.CycleMinChunk4
import Collatz.CycleMinChunk5
import Collatz.CycleMinChunk6
import Collatz.CycleMinChunk7
import Collatz.CycleMinChunk8
import Collatz.CycleMinChunk9
import Collatz.CycleMinChunk10
import Collatz.CycleMinChunk11
import Collatz.CycleMinChunk12
import Collatz.CycleMinChunk13
import Collatz.CycleMinChunk14
import Collatz.CycleMinChunk15

/-!
# Satz 151: Zyklen mit höchstens 28 ungeraden Schritten sind trivial (für jede Länge `p`)

**Idee.** Das Minimum `m` eines Zyklus fällt nie unter sich selbst: `m ≤ T^j(m)` für alle `j`.
Jede Zahl `2 ≤ n < 2^20` fällt aber nach höchstens 200 Schritten echt unter sich
(Kernel-Prüfung in 16 Blöcken, `CycleMinChunk0` bis `CycleMinChunk15`). Also ist ein
nichttriviales Zyklenminimum `m ≥ B = 2^20`.

Mit der Zyklengleichung `m · (2^p − 3^O) = c` und der Böhm–Sontacchi-Schranke
`c · 2^O + 2^p · 2^O ≤ 2^p · 3^O` folgt `2^p · (B·2^O + 2^O − 3^O) ≤ B · 2^O · 3^O`.
Wegen `2^p > 3^O` ist `2^p` mindestens die kleinste Zweierpotenz `2^q` über `3^O`, und für
jedes `O ≤ 28` widerspricht schon `2^q` dieser Ungleichung (29 Zahlvergleiche).
Die Schranke wächst mit `B`: jede Verdoppelung von `B` schiebt die Grenze für `O` weiter,
allerdings stets nur bis zur nächsten guten Annäherung `2^q ≈ 3^O` (hier `O = 29`).
-/

namespace Collatz

theorem dkAll : dscChk 0 1048576 = true := by
  have h0 := dkBlock0
  have h1 := dscChk_append (a := 0) 65536 65536 h0 dkBlock1
  have h2 := dscChk_append (a := 0) 131072 65536 h1 dkBlock2
  have h3 := dscChk_append (a := 0) 196608 65536 h2 dkBlock3
  have h4 := dscChk_append (a := 0) 262144 65536 h3 dkBlock4
  have h5 := dscChk_append (a := 0) 327680 65536 h4 dkBlock5
  have h6 := dscChk_append (a := 0) 393216 65536 h5 dkBlock6
  have h7 := dscChk_append (a := 0) 458752 65536 h6 dkBlock7
  have h8 := dscChk_append (a := 0) 524288 65536 h7 dkBlock8
  have h9 := dscChk_append (a := 0) 589824 65536 h8 dkBlock9
  have h10 := dscChk_append (a := 0) 655360 65536 h9 dkBlock10
  have h11 := dscChk_append (a := 0) 720896 65536 h10 dkBlock11
  have h12 := dscChk_append (a := 0) 786432 65536 h11 dkBlock12
  have h13 := dscChk_append (a := 0) 851968 65536 h12 dkBlock13
  have h14 := dscChk_append (a := 0) 917504 65536 h13 dkBlock14
  exact dscChk_append (a := 0) 983040 65536 h14 dkBlock15

private theorem mb_core {P c m A W B Q : Nat} (hlt : A < P) (hP : Q ≤ P) (heq : m * (P - A) = c)
    (hU : c * W + P * W ≤ P * A) (hm : B ≤ m) (hA : A ≤ B * W)
    (hk : B * W * A < Q * (B * W + W - A)) : False := by
  have h1 : B * (P - A) ≤ c := by rw [← heq]; exact Nat.mul_le_mul_right _ hm
  have h2 : B * (P - A) * W ≤ c * W := Nat.mul_le_mul_right _ h1
  have e1 : B * (P - A) * W + B * W * A = B * W * P := by
    obtain ⟨k, rfl⟩ : ∃ k, P = A + k := ⟨P - A, by omega⟩
    rw [show A + k - A = k by omega, Nat.mul_add, Nat.mul_right_comm B k W, Nat.add_comm]
  have e2 : P * (B * W + W - A) + P * A = B * W * P + P * W := by
    rw [← Nat.mul_add, show B * W + W - A + A = B * W + W by omega, Nat.mul_add,
      Nat.mul_comm P (B * W)]
  have e4 : Q * (B * W + W - A) ≤ P * (B * W + W - A) := Nat.mul_le_mul_right _ hP
  generalize B * (P - A) * W = u1 at *
  generalize B * W * A = u2 at *
  generalize B * W * P = u3 at *
  generalize P * (B * W + W - A) = u4 at *
  generalize Q * (B * W + W - A) = u5 at *
  generalize c * W = u6 at *
  generalize P * W = u7 at *
  generalize P * A = u8 at *
  omega

def qtab (O : Nat) : Nat :=
  [1, 2, 4, 5, 7, 8, 10, 12, 13, 15, 16, 18, 20, 21, 23, 24, 26, 27, 29, 31, 32, 34, 35, 37,
    39, 40, 42, 43, 45].getD O 0

def okO (B O : Nat) : Bool :=
  Nat.ble (2 ^ (qtab O - 1)) (3 ^ O) && Nat.ble (3 ^ O) (B * 2 ^ O) &&
    Nat.blt (B * 2 ^ O * 3 ^ O) (2 ^ qtab O * (B * 2 ^ O + 2 ^ O - 3 ^ O))

def okUpTo (B : Nat) : Nat → Bool
  | 0 => okO B 0
  | n + 1 => okO B (n + 1) && okUpTo B n

theorem okUpTo_sound {B : Nat} : ∀ n, okUpTo B n = true → ∀ O, O ≤ n → okO B O = true := by
  intro n
  induction n with
  | zero => intro h O hO; rw [show O = 0 by omega]; exact h
  | succ n ih =>
    intro h O hO
    have h' := Bool.and_eq_true_iff.mp (show (okO B (n + 1) && okUpTo B n) = true from h)
    rcases Nat.lt_or_ge O (n + 1) with hl | hg
    · exact ih h'.2 O (by omega)
    · rw [show O = n + 1 by omega]; exact h'.1

theorem ok28 : okUpTo 1048576 28 = true := by decide +kernel

/-- Aus `okO B O` und `m ≥ B` folgt: kein Zyklus. -/
theorem mb_of_ok {B O p m c : Nat} (hok : okO B O = true) (hlt : 3 ^ O < 2 ^ p)
    (heq : m * (2 ^ p - 3 ^ O) = c) (hU : c * 2 ^ O + 2 ^ p * 2 ^ O ≤ 2 ^ p * 3 ^ O)
    (hm : B ≤ m) : False := by
  have h := Bool.and_eq_true_iff.mp hok
  have h' := Bool.and_eq_true_iff.mp h.1
  have hq1 := Nat.le_of_ble_eq_true h'.1
  have hA := Nat.le_of_ble_eq_true h'.2
  have hk : B * 2 ^ O * 3 ^ O < 2 ^ qtab O * (B * 2 ^ O + 2 ^ O - 3 ^ O) :=
    Nat.le_of_ble_eq_true h.2
  have hP : 2 ^ qtab O ≤ 2 ^ p := by
    apply Nat.pow_le_pow_right (by decide)
    rcases Nat.lt_or_ge p (qtab O) with hl | hg
    · exfalso
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p ≤ qtab O - 1 by omega)
      omega
    · exact hg
  exact mb_core hlt hP heq hU hm hA hk


/-- Das Minimum `m ≥ 2` einer Bahn, die nie unter `m` fällt, ist mindestens `2^20`. -/
theorem cycle_min_ge_pow20 {m : Nat} (hm : 2 ≤ m) (hmin : ∀ j, m ≤ Titer j m) : 1048576 ≤ m := by
  rcases Nat.lt_or_ge m 1048576 with h | h
  · obtain ⟨j, hj⟩ := dscChk_sound 1048576 dkAll m h (by omega)
    have := hmin j
    rw [Nat.zero_add] at hj
    omega
  · exact h

private theorem mb_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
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

/-- **Satz 151: Zyklen mit höchstens 28 ungeraden Schritten sind trivial.** Ist `x ≥ 1` ein
Glied eines Zyklus der Länge `p ≥ 1` mit `oddsT p x ≤ 28`, so ist `x = 1` oder `x = 2`. -/
theorem cycle_odds_le28_trivial {x p : Nat} (hp : 0 < p) (hx : 0 < x)
    (hc : Titer p x = x) (hO : oddsT p x ≤ 28) : x = 1 ∨ x = 2 := by
  obtain ⟨i, hi, hmin, hodd, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, hom⟩ := cycle_rot hc i
  have hm0 : 0 < Titer i x := by omega
  have hOm : oddsT p (Titer i x) ≤ 28 := by rw [hom]; exact hO
  have hminm : ∀ j, Titer i x ≤ Titer j (Titer i x) := by
    intro j; rw [← Titer_add]; exact hmin (i + j)
  have hm1 : Titer i x = 1 := by
    rcases Nat.lt_or_ge (Titer i x) 2 with h | h
    · omega
    · exfalso
      exact mb_of_ok (okUpTo_sound 28 ok28 _ hOm) (cycle_three_pow_lt hp hm0 hcm)
        (cycle_equation hcm) (cT_upper p (Titer i x)) (cycle_min_ge_pow20 h hminm)
  have hx' : Titer (p - i) (Titer i x) = x := by
    rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
  rw [hm1] at hx'
  rw [← hx']
  exact mb_triv _ 1 (Or.inl rfl)

end Collatz
