import Collatz.CycleTransfer
import Collatz.CycleLengthRigid

/-!
# Satz 156 und 157: Produktschranke für Zyklen (Verallgemeinerung von Satz 91)

Entlang eines Zyklus ist das Produkt der Quotienten `T(x)/x` gleich `1`. Ein ungerader Schritt
multipliziert mit `(3x+1)/(2x) ≤ (3m+1)/(2m)`, wenn `m ≤ x` das Zyklenminimum ist, ein gerader mit
`1/2`. Daraus folgt für einen Zyklus der Länge `p` mit `O` ungeraden Schritten und Minimum `m`:

  `2^p · m^O ≤ (3m+1)^O`  (Satz 156).

Das ist viel schärfer als die Abschätzung über die Zyklengleichung allein, denn der Fehler wächst
nur wie `(1 + 1/(3m))^O`. Zusammen mit `3^O < 2^p` und dem Abstieg unter `2^20` (Satz 151)
folgt: Jeder Zyklus mit weniger als `2966` ungeraden Schritten ist trivial (Satz 157).
Die Grenze ist scharf für die Methode: bei `O = 2966` reicht `m ≥ 2^20` nicht mehr.
-/

namespace Collatz

/-- Produktungleichung entlang einer Bahn, die nie unter `m` fällt. -/
theorem orbit_minprod_bound {m : Nat} : ∀ k x, (∀ j, m ≤ Titer j x) →
    2 ^ k * m ^ oddsT k x * Titer k x ≤ (3 * m + 1) ^ oddsT k x * x := by
  intro k
  induction k with
  | zero =>
    intro x _
    show 2 ^ 0 * m ^ 0 * x ≤ (3 * m + 1) ^ 0 * x
    simp only [Nat.pow_zero, Nat.one_mul, Nat.le_refl]
  | succ k ih =>
    intro x hx
    have hy : ∀ j, m ≤ Titer j (T x) := fun j => hx (j + 1)
    have h := ih (T x) hy
    have hmx : m ≤ x := hx 0
    show 2 ^ (k + 1) * m ^ ((if x % 2 = 1 then 1 else 0) + oddsT k (T x)) * Titer k (T x) ≤
      (3 * m + 1) ^ ((if x % 2 = 1 then 1 else 0) + oddsT k (T x)) * x
    generalize hO : oddsT k (T x) = O at h
    generalize hA : Titer k (T x) = A at h
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · rw [if_neg (by omega), Nat.zero_add]
      have hT : T x = x / 2 := by unfold T; rw [if_pos h2]
      rw [hT] at h
      have hx2 : 2 * (x / 2) = x := by omega
      calc 2 ^ (k + 1) * m ^ O * A = 2 * (2 ^ k * m ^ O * A) := by
              rw [Nat.pow_succ]; ac_rfl
        _ ≤ 2 * ((3 * m + 1) ^ O * (x / 2)) := Nat.mul_le_mul_left 2 h
        _ = (3 * m + 1) ^ O * (2 * (x / 2)) := by
              ac_rfl
        _ = (3 * m + 1) ^ O * x := by rw [hx2]
    · rw [if_pos h2]
      have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
      rw [hT] at h
      have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      have hkey : m * (3 * x + 1) ≤ (3 * m + 1) * x := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_left_comm, Nat.mul_assoc]
        exact Nat.add_le_add_left hmx _
      calc 2 ^ (k + 1) * m ^ (1 + O) * A = (2 * m) * (2 ^ k * m ^ O * A) := by
              rw [Nat.pow_succ, Nat.add_comm 1 O, Nat.pow_succ]; ac_rfl
        _ ≤ (2 * m) * ((3 * m + 1) ^ O * ((3 * x + 1) / 2)) := Nat.mul_le_mul_left _ h
        _ = (3 * m + 1) ^ O * (m * (2 * ((3 * x + 1) / 2))) := by
              ac_rfl
        _ = (3 * m + 1) ^ O * (m * (3 * x + 1)) := by rw [hx2]
        _ ≤ (3 * m + 1) ^ O * ((3 * m + 1) * x) := Nat.mul_le_mul_left _ hkey
        _ = (3 * m + 1) ^ (1 + O) * x := by
              rw [Nat.add_comm 1 O, Nat.pow_succ]; ac_rfl

/-- **Satz 156 (Produktschranke).** Hat ein Zyklus durch `x` die Länge `p`, `O` ungerade Schritte
und liegen alle Glieder bei mindestens `m`, so gilt `2^p · m^O ≤ (3m+1)^O`. -/
theorem cycle_product_bound_ge {m x p : Nat} (hx : 0 < x) (hc : Titer p x = x)
    (hmin : ∀ j, m ≤ Titer j x) : 2 ^ p * m ^ oddsT p x ≤ (3 * m + 1) ^ oddsT p x := by
  have h := orbit_minprod_bound p x hmin
  rw [hc] at h
  exact Nat.le_of_mul_le_mul_right h hx

/-- Abschwächung auf eine untere Schranke `B ≤ m` des Minimums. -/
theorem product_bound_mono {B m O P : Nat} (hB : 0 < B) (hBm : B ≤ m)
    (h : P * m ^ O ≤ (3 * m + 1) ^ O) : P * B ^ O ≤ (3 * B + 1) ^ O := by
  have hm : 0 < m := Nat.lt_of_lt_of_le hB hBm
  have hcross : (3 * m + 1) * B ≤ (3 * B + 1) * m := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_comm m B]
    exact Nat.add_le_add_left hBm _
  have hp := Nat.pow_le_pow_left hcross O
  rw [Nat.mul_pow, Nat.mul_pow] at hp
  have hmO : 0 < m ^ O := Nat.pow_pos hm
  apply Nat.le_of_mul_le_mul_right _ hmO
  calc P * B ^ O * m ^ O = P * m ^ O * B ^ O := by
          ac_rfl
    _ ≤ (3 * m + 1) ^ O * B ^ O := Nat.mul_le_mul_right _ h
    _ ≤ (3 * B + 1) ^ O * m ^ O := hp

/-- Prüfung für ein `O` mit Exponent `q`: `2^q ≤ 2·3^O` und `(3B+1)^O < 2^q · B^O`. -/
def mpOk (B O q : Nat) : Bool :=
  Nat.ble (2 ^ q) (2 * 3 ^ O) && Nat.blt ((3 * B + 1) ^ O) (2 ^ q * B ^ O)

/-- Nächster Exponent: kleinstes `q' ∈ {q, q+1, q+2}` mit `3^O < 2^q'`. -/
def mpNq (O q : Nat) : Nat :=
  if Nat.blt (3 ^ O) (2 ^ q) then q else if Nat.blt (3 ^ O) (2 ^ (q + 1)) then q + 1 else q + 2

/-- Prüft `mpOk` für `n` aufeinanderfolgende Werte von `O`. -/
def mpGo (B : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, O, q => mpOk B O (mpNq O q) && mpGo B n (O + 1) (mpNq O q)

theorem mpGo_sound {B : Nat} : ∀ n O q, mpGo B n O q = true →
    ∀ O', O ≤ O' → O' < O + n → ∃ q', mpOk B O' q' = true := by
  intro n
  induction n with
  | zero => intro O q _ O' h1 h2; exact absurd h2 (by omega)
  | succ n ih =>
    intro O q h O' h1 h2
    have h' : mpOk B O (mpNq O q) = true ∧ mpGo B n (O + 1) (mpNq O q) = true := by
      simpa only [mpGo, Bool.and_eq_true] using h
    rcases Nat.lt_or_ge O' (O + 1) with hl | hg
    · have hO : O' = O := by omega
      rw [hO]; exact ⟨_, h'.1⟩
    · exact ih (O + 1) (mpNq O q) h'.2 O' hg (by omega)

theorem mpGo2966 : mpGo 1048576 2966 0 0 = true := by decide +kernel

private theorem pb_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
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

/-- **Satz 157.** Jeder Collatz-Zyklus mit weniger als `2966` ungeraden Schritten ist trivial. -/
theorem cycle_odds_lt2966_trivial {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hO : oddsT p x < 2966) : x = 1 ∨ x = 2 := by
  obtain ⟨i, hi, hmin, hodd, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, hom⟩ := cycle_rot hc i
  have hm0 : 0 < Titer i x := by omega
  have hminm : ∀ j, Titer i x ≤ Titer j (Titer i x) := by
    intro j; rw [← Titer_add]; exact hmin (i + j)
  have hm1 : Titer i x = 1 := by
    rcases Nat.lt_or_ge (Titer i x) 2 with h | h
    · omega
    · exfalso
      have hB := cycle_min_ge_of_descent descent_below_pow20 h hminm
      have hlt := cycle_three_pow_lt hp hm0 hcm
      have hprod := product_bound_mono (by decide) hB (cycle_product_bound_ge hm0 hcm hminm)
      rw [hom] at hlt hprod
      obtain ⟨q, hq⟩ := mpGo_sound 2966 0 0 mpGo2966 (oddsT p x) (Nat.zero_le _) (by omega)
      have hq' : Nat.ble (2 ^ q) (2 * 3 ^ oddsT p x) = true ∧
          Nat.blt ((3 * 1048576 + 1) ^ oddsT p x) (2 ^ q * 1048576 ^ oddsT p x) = true := by
        simpa only [mpOk, Bool.and_eq_true] using hq
      have h1 := Nat.le_of_ble_eq_true hq'.1
      have h2 : (3 * 1048576 + 1) ^ oddsT p x + 1 ≤ 2 ^ q * 1048576 ^ oddsT p x :=
        Nat.le_of_ble_eq_true hq'.2
      have hqp : q ≤ p := by
        rcases Nat.lt_or_ge p q with hl | hg
        · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p + 1 ≤ q by omega)
          rw [Nat.pow_succ] at this
          omega
        · exact hg
      have h3 : 2 ^ q * 1048576 ^ oddsT p x ≤ 2 ^ p * 1048576 ^ oddsT p x :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hqp)
      omega
  have hx' : Titer (p - i) (Titer i x) = x := by
    rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
  rw [hm1] at hx'
  rw [← hx']
  exact pb_triv _ 1 (Or.inl rfl)

end Collatz
