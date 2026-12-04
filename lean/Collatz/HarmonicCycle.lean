import Collatz.MaxProductBound

/-!
# Satz 162: Kehrwertsumme eines Zyklus

Über einen Zyklus der Länge `p` mit `O` ungeraden Schritten gilt `∏ (3 + 1/x) = 2^p`, das Produkt
über die ungeraden Glieder `x`. Multipliziert man das Produkt aus und behält nur die Terme vom
Grad `O` und `O-1`, folgt

  `3^O + 3^(O-1) · ∑ 1/x ≤ 2^p`,  also  `∑ 1/x ≤ 3 (2^p - 3^O) / 3^O`.

Alles wird ganzzahlig geführt: `hD` ist das Produkt der ungeraden Glieder, `hU` das Produkt der
`3x+1`, `hS` die elementarsymmetrische Summe `∑_i ∏_{j≠i} x_j` (also `hD · ∑ 1/x`), und `hC y`
zählt die ungeraden Glieder `≤ y`.

Folgerungen: Ein Zyklus hat höchstens `3y(2^p - 3^O)/3^O` ungerade Glieder unterhalb von `y`.
Mit `y = M` (Maximum) ergibt sich Satz 161 erneut. Beweis ohne Auswahlaxiom.
-/

namespace Collatz

/-- Produkt der ungeraden Glieder unter den ersten `k`. -/
def hD : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, x => (if x % 2 = 1 then x else 1) * hD k (T x)

/-- Produkt der Werte `3x+1` über die ungeraden Glieder unter den ersten `k`. -/
def hU : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, x => (if x % 2 = 1 then 3 * x + 1 else 1) * hU k (T x)

/-- Elementarsymmetrische Summe `∑_i ∏_{j≠i} x_j` über die ungeraden Glieder. -/
def hS : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => if x % 2 = 1 then hS k (T x) * x + hD k (T x) else hS k (T x)

/-- Anzahl der ungeraden Glieder `≤ y` unter den ersten `k`. -/
def hC (y : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 1 then (if x ≤ y then 1 else 0) else 0) + hC y k (T x)

theorem hD_pos : ∀ k x, 0 < hD k x := by
  intro k
  induction k with
  | zero => intro x; show 0 < 1; exact Nat.one_pos
  | succ k ih =>
    intro x
    show 0 < (if x % 2 = 1 then x else 1) * hD k (T x)
    apply Nat.mul_pos _ (ih _)
    split
    · omega
    · exact Nat.one_pos

/-- Bahnidentität `2^k · hD · T^k(x) = x · hU`. -/
theorem harm_identity : ∀ k x, 2 ^ k * hD k x * Titer k x = x * hU k x := by
  intro k
  induction k with
  | zero => intro x; show 2 ^ 0 * 1 * x = x * 1; simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
  | succ k ih =>
    intro x
    have h := ih (T x)
    show 2 ^ (k + 1) * ((if x % 2 = 1 then x else 1) * hD k (T x)) * Titer k (T x) =
      x * ((if x % 2 = 1 then 3 * x + 1 else 1) * hU k (T x))
    generalize hd : hD k (T x) = d at h
    generalize hu : hU k (T x) = u at h
    generalize ha : Titer k (T x) = a at h
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · rw [if_neg (by omega), if_neg (by omega)]
      have hT : T x = x / 2 := by unfold T; rw [if_pos h2]
      rw [hT] at h
      have hx2 : 2 * (x / 2) = x := by omega
      calc 2 ^ (k + 1) * (1 * d) * a = 2 * (2 ^ k * d * a) := by rw [Nat.pow_succ]; ac_rfl
        _ = 2 * (x / 2 * u) := by rw [h]
        _ = (2 * (x / 2)) * u := by ac_rfl
        _ = x * (1 * u) := by rw [hx2, Nat.one_mul]
    · rw [if_pos h2, if_pos h2]
      have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
      rw [hT] at h
      have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      calc 2 ^ (k + 1) * (x * d) * a = x * (2 * (2 ^ k * d * a)) := by rw [Nat.pow_succ]; ac_rfl
        _ = x * (2 * ((3 * x + 1) / 2 * u)) := by rw [h]
        _ = x * ((2 * ((3 * x + 1) / 2)) * u) := by ac_rfl
        _ = x * ((3 * x + 1) * u) := by rw [hx2]

/-- Ausmultiplizieren: `3·hU ≥ 3^(o+1)·hD + 3^o·hS`. -/
theorem harm_expand : ∀ k x,
    3 ^ (oddsT k x + 1) * hD k x + 3 ^ oddsT k x * hS k x ≤ 3 * hU k x := by
  intro k
  induction k with
  | zero => intro x; show 3 ^ (0 + 1) * 1 + 3 ^ 0 * 0 ≤ 3 * 1; decide
  | succ k ih =>
    intro x
    have h := ih (T x)
    show 3 ^ ((if x % 2 = 1 then 1 else 0) + oddsT k (T x) + 1) *
        ((if x % 2 = 1 then x else 1) * hD k (T x)) +
      3 ^ ((if x % 2 = 1 then 1 else 0) + oddsT k (T x)) *
        (if x % 2 = 1 then hS k (T x) * x + hD k (T x) else hS k (T x)) ≤
      3 * ((if x % 2 = 1 then 3 * x + 1 else 1) * hU k (T x))
    generalize hd : hD k (T x) = d at h
    generalize hu : hU k (T x) = u at h
    generalize hs : hS k (T x) = s at h
    generalize ho : oddsT k (T x) = o at h
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        Nat.zero_add, Nat.one_mul, Nat.one_mul]
      exact h
    · rw [if_pos h2, if_pos h2, if_pos h2, if_pos h2]
      have e1 : 3 ^ (1 + o + 1) * (x * d) + 3 ^ (1 + o) * (s * x + d)
          = 3 * x * (3 ^ (o + 1) * d + 3 ^ o * s) + 3 ^ (o + 1) * d := by
        rw [show 1 + o + 1 = (o + 1) + 1 by omega, show 1 + o = o + 1 by omega,
          Nat.pow_succ 3 (o + 1), Nat.pow_succ 3 o, Nat.mul_add, Nat.mul_add]
        ac_rfl
      have e2 : 3 * ((3 * x + 1) * u) = 3 * x * (3 * u) + 3 * u := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; ac_rfl
      rw [e1, e2]
      apply Nat.add_le_add (Nat.mul_le_mul_left _ h)
      calc 3 ^ (o + 1) * d ≤ 3 ^ (o + 1) * d + 3 ^ o * s := Nat.le_add_right _ _
        _ ≤ 3 * u := h

/-- Kleine Glieder: `y · hS ≥ hC y · hD`. -/
theorem harm_count (y : Nat) : ∀ k x, hC y k x * hD k x ≤ y * hS k x := by
  intro k
  induction k with
  | zero => intro x; show 0 * 1 ≤ y * 0; simp
  | succ k ih =>
    intro x
    have h := ih (T x)
    show ((if x % 2 = 1 then (if x ≤ y then 1 else 0) else 0) + hC y k (T x)) *
        ((if x % 2 = 1 then x else 1) * hD k (T x)) ≤
      y * (if x % 2 = 1 then hS k (T x) * x + hD k (T x) else hS k (T x))
    generalize hd : hD k (T x) = d at h
    generalize hs : hS k (T x) = s at h
    generalize hc : hC y k (T x) = c at h
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_add, Nat.one_mul]
      exact h
    · rw [if_pos h2, if_pos h2, if_pos h2]
      have hcx : c * (x * d) ≤ y * s * x := by
        calc c * (x * d) = (c * d) * x := by ac_rfl
          _ ≤ (y * s) * x := Nat.mul_le_mul_right _ h
      by_cases hxy : x ≤ y
      · rw [if_pos hxy]
        calc (1 + c) * (x * d) = x * d + c * (x * d) := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ y * d + y * s * x := Nat.add_le_add (Nat.mul_le_mul_right _ hxy) hcx
          _ = y * (s * x + d) := by rw [Nat.mul_add]; ac_rfl
      · rw [if_neg hxy, Nat.zero_add]
        calc c * (x * d) ≤ y * s * x := hcx
          _ ≤ y * s * x + y * d := Nat.le_add_right _ _
          _ = y * (s * x + d) := by rw [Nat.mul_add]; ac_rfl

/-- **Satz 162 (Kehrwertsumme).** In einem Zyklus der Länge `p` durch `x > 0` mit `O` ungeraden
Schritten gilt `3^(O+1)·hD + 3^O·hS ≤ 3·2^p·hD`, d.h. `∑ 1/x ≤ 3(2^p - 3^O)/3^O`. -/
theorem cycle_harmonic {x p : Nat} (hx : 0 < x) (hc : Titer p x = x) :
    3 ^ (oddsT p x + 1) * hD p x + 3 ^ oddsT p x * hS p x ≤ 3 * 2 ^ p * hD p x := by
  have hid := harm_identity p x
  rw [hc] at hid
  have hU : hU p x = 2 ^ p * hD p x := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [← hid]; ac_rfl
  have h := harm_expand p x
  rw [hU, ← Nat.mul_assoc] at h
  exact h

/-- **Satz 162, Zählform.** Ein Zyklus hat höchstens `3y(2^p - 3^O)/3^O` ungerade Glieder `≤ y`:
`3^O · C + 3^(O+1) · y ≤ 3 · y · 2^p`. -/
theorem cycle_small_members {x p : Nat} (y : Nat) (hx : 0 < x) (hc : Titer p x = x) :
    3 ^ oddsT p x * hC y p x + 3 ^ (oddsT p x + 1) * y ≤ 3 * y * 2 ^ p := by
  have h := cycle_harmonic hx hc
  have hcnt := harm_count y p x
  have hD0 := hD_pos p x
  generalize hO : oddsT p x = O at h
  generalize hd : hD p x = d at h hcnt hD0
  generalize hs : hS p x = s at h hcnt
  generalize hcc : hC y p x = c at hcnt
  apply Nat.le_of_mul_le_mul_right _ hD0
  calc (3 ^ O * c + 3 ^ (O + 1) * y) * d
      = 3 ^ O * (c * d) + y * (3 ^ (O + 1) * d) := by rw [Nat.add_mul]; ac_rfl
    _ ≤ 3 ^ O * (y * s) + y * (3 ^ (O + 1) * d) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hcnt) _
    _ = y * (3 ^ (O + 1) * d + 3 ^ O * s) := by rw [Nat.mul_add y]; ac_rfl
    _ ≤ y * (3 * 2 ^ p * d) := Nat.mul_le_mul_left _ h
    _ = 3 * y * 2 ^ p * d := by ac_rfl

theorem hC_all {M : Nat} : ∀ k x, (∀ j, Titer j x ≤ M) → hC M k x = oddsT k x := by
  intro k
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    show (if x % 2 = 1 then (if x ≤ M then 1 else 0) else 0) + hC M k (T x) =
      (if x % 2 = 1 then 1 else 0) + oddsT k (T x)
    have h0 : x ≤ M := hx 0
    rw [ih (T x) (fun j => hx (j + 1)), if_pos h0]

/-- Mit `y = M` folgt Satz 161 erneut aus der Kehrwertsumme. -/
theorem cycle_max_lower' {M x p : Nat} (hx : 0 < x) (hc : Titer p x = x)
    (hmax : ∀ j, Titer j x ≤ M) :
    oddsT p x * 3 ^ oddsT p x + 3 ^ (oddsT p x + 1) * M ≤ 3 * M * 2 ^ p := by
  have h := cycle_small_members M hx hc
  rw [hC_all p x hmax, Nat.mul_comm (3 ^ oddsT p x)] at h
  exact h

end Collatz
