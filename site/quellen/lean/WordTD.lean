import Collatz.CycleScaled

/-!
# Jedes Paritätswort trägt einen `3n + D`-Zyklus

Für ein Wort `w ∈ {0,1}^p` mit `O` Einsen sei
`c(w) = Σ_{w_i = 1} 3^{(Einsen nach i)} · 2^i` (rekursiv: `c(b :: v) = [b]·3^{O(v)} + 2·c(v)`)
und `D = 2^p − 3^O`. Dann gilt rein kombinatorisch, ohne irgendeine Collatz-Bahn:

* `c(w)` ist genau dann ungerade, wenn `w` mit `1` beginnt, und
  `T_D(c(w)) = c(Drehung von w um eine Stelle)`.
  Die c-Werte der `p` Drehungen bilden also **immer** einen Zyklus der `3n + D`-Abbildung,
  mit demselben Paritätswort `w`.
* Teilt `D` den Wert `c(w)`, dann ist `x = c(w)/D` ein Startpunkt eines `3n+1`-Zyklus der
  Länge `p`. Umgekehrt teilt `D` für jeden `3n+1`-Zyklus den c-Wert seines Worts.

Ein nichttrivialer `3n+1`-Zyklus existiert also genau dann, wenn für ein Wort mit
`3^O < 2^p` die Teilbarkeit `2^p − 3^O ∣ c(w)` gilt (bis auf die trivialen Wörter des
Zyklus `1 → 2 → 1`). Das ist die vollständige Übersetzung der Zyklenfrage in eine
Teilbarkeitsfrage über Wörter (Böhm–Sontacchi, Lagarias), hier in Lean bewiesen.
-/

namespace Collatz

/-- Anzahl der Einsen eines Worts. -/
def onesW : List Bool → Nat
  | [] => 0
  | b :: v => (if b then 1 else 0) + onesW v

/-- Der c-Wert eines Worts. -/
def cW : List Bool → Nat
  | [] => 0
  | b :: v => (if b then 3 ^ onesW v else 0) + 2 * cW v

/-- Drehung um eine Stelle nach links. -/
def rot1 : List Bool → List Bool
  | [] => []
  | b :: v => v ++ [b]

/-- `j`-fache Drehung. -/
def rotN : Nat → List Bool → List Bool
  | 0, w => w
  | j + 1, w => rotN j (rot1 w)

theorem onesW_append_single (b : Bool) : ∀ v : List Bool,
    onesW (v ++ [b]) = onesW v + (if b then 1 else 0) := by
  intro v
  induction v with
  | nil => show (if b then 1 else 0) + 0 = 0 + (if b then 1 else 0); omega
  | cons a v ih =>
    show (if a then 1 else 0) + onesW (v ++ [b]) = (if a then 1 else 0) + onesW v + _
    rw [ih]; omega

theorem cW_append_single (b : Bool) : ∀ v : List Bool,
    cW (v ++ [b]) = (if b then 3 else 1) * cW v + (if b then 2 ^ v.length else 0) := by
  intro v
  induction v with
  | nil => cases b <;> rfl
  | cons a v ih =>
    show (if a then 3 ^ onesW (v ++ [b]) else 0) + 2 * cW (v ++ [b]) =
      (if b then 3 else 1) * ((if a then 3 ^ onesW v else 0) + 2 * cW v) +
        (if b then 2 ^ (v.length + 1) else 0)
    rw [ih, onesW_append_single]
    cases a <;> cases b <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, Nat.add_zero, Nat.zero_add,
        Nat.one_mul, Nat.pow_succ, Nat.mul_add] <;> omega

theorem length_rot1 : ∀ w : List Bool, (rot1 w).length = w.length
  | [] => rfl
  | b :: v => by show (v ++ [b]).length = v.length + 1; rw [List.length_append]; rfl

theorem onesW_rot1 : ∀ w : List Bool, onesW (rot1 w) = onesW w
  | [] => rfl
  | b :: v => by
    show onesW (v ++ [b]) = (if b then 1 else 0) + onesW v
    rw [onesW_append_single]; omega

/-- **Satz 147 (a): Ein Schritt der `3n+D`-Abbildung ist eine Drehung des Worts.** -/
theorem TD_cW_rot1 (w : List Bool) (h : 3 ^ onesW w < 2 ^ w.length) :
    TD (2 ^ w.length - 3 ^ onesW w) (cW w) = cW (rot1 w) := by
  cases w with
  | nil => exact absurd h (by decide)
  | cons b v =>
    show TD (2 ^ (v.length + 1) - 3 ^ ((if b then 1 else 0) + onesW v))
        ((if b then 3 ^ onesW v else 0) + 2 * cW v) = cW (v ++ [b])
    rw [cW_append_single]
    cases b
    · show TD _ (0 + 2 * cW v) = 1 * cW v + 0
      unfold TD
      rw [if_pos (by omega)]; omega
    · have h' : 3 ^ (1 + onesW v) < 2 ^ (v.length + 1) := h
      have e3 : 3 ^ (1 + onesW v) = 3 * 3 ^ onesW v := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      have e2 : 2 ^ (v.length + 1) = 2 * 2 ^ v.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have ho := three_pow_odd (onesW v)
      show TD (2 ^ (v.length + 1) - 3 ^ (1 + onesW v)) (3 ^ onesW v + 2 * cW v) =
        3 * cW v + 2 ^ v.length
      unfold TD
      rw [if_neg (by omega), e3, e2]
      rw [e3, e2] at h'
      omega

theorem length_rotN : ∀ j w, (rotN j w).length = w.length
  | 0, _ => rfl
  | j + 1, w => by show (rotN j (rot1 w)).length = _; rw [length_rotN j, length_rot1]

theorem onesW_rotN : ∀ j w, onesW (rotN j w) = onesW w
  | 0, _ => rfl
  | j + 1, w => by show onesW (rotN j (rot1 w)) = _; rw [onesW_rotN j, onesW_rot1]

/-- `p`-fache Drehung eines Worts der Länge `p` ist die Identität. -/
theorem rotN_append : ∀ (u v : List Bool), rotN u.length (u ++ v) = v ++ u
  | [], v => by show v = v ++ []; rw [List.append_nil]
  | b :: u, v => by
    show rotN u.length (rot1 (b :: (u ++ v))) = v ++ (b :: u)
    show rotN u.length ((u ++ v) ++ [b]) = _
    rw [List.append_assoc, rotN_append u (v ++ [b]), List.append_assoc]; rfl

theorem rotN_length (w : List Bool) : rotN w.length w = w := by
  have := rotN_append w []
  rw [List.append_nil, List.nil_append] at this
  exact this

/-- `T_D` iteriert: `j` Schritte sind `j` Drehungen. -/
def TDiter (D : Nat) : Nat → Nat → Nat
  | 0, n => n
  | j + 1, n => TDiter D j (TD D n)

private theorem tditer_succ (D : Nat) : ∀ j n, TDiter D (j + 1) n = TD D (TDiter D j n) := by
  intro j
  induction j with
  | zero => intro n; rfl
  | succ j ih => intro n; show TDiter D (j + 1) (TD D n) = _; rw [ih]; rfl

private theorem rotN_succ : ∀ j w, rotN (j + 1) w = rot1 (rotN j w)
  | 0, _ => rfl
  | j + 1, w => by show rotN (j + 1) (rot1 w) = _; rw [rotN_succ j]; rfl

theorem TDiter_cW (w : List Bool) (h : 3 ^ onesW w < 2 ^ w.length) :
    ∀ j, TDiter (2 ^ w.length - 3 ^ onesW w) j (cW w) = cW (rotN j w) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tditer_succ, ih, rotN_succ]
    have h' : 3 ^ onesW (rotN j w) < 2 ^ (rotN j w).length := by
      rw [onesW_rotN, length_rotN]; exact h
    have := TD_cW_rot1 (rotN j w) h'
    rw [onesW_rotN, length_rotN] at this
    exact this

/-- **Satz 147 (b): Jedes Wort mit `3^O < 2^p` trägt einen `3n+D`-Zyklus.** Nach `p`
Schritten kehrt `T_D` zu `c(w)` zurück. -/
theorem word_TD_cycle (w : List Bool) (h : 3 ^ onesW w < 2 ^ w.length) :
    TDiter (2 ^ w.length - 3 ^ onesW w) w.length (cW w) = cW w := by
  rw [TDiter_cW w h, rotN_length]

private theorem wt_succ : ∀ k n, Titer (k + 1) n = T (Titer k n) := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih => intro n; show Titer (k + 1) (T n) = T (Titer (k + 1) n); rw [ih]; rfl

/-- **Satz 147 (c): Teilbarkeit erzeugt einen `3n+1`-Zyklus.** Teilt `D = 2^p − 3^O` den
c-Wert eines Worts der Länge `p`, so ist `x = c(w)/D` ein Startpunkt eines Zyklus der
Länge `p`, und `D · T^j(x)` ist der c-Wert der `j`-ten Drehung. -/
theorem word_cycle_of_dvd (w : List Bool) (h : 3 ^ onesW w < 2 ^ w.length)
    (hd : (2 ^ w.length - 3 ^ onesW w) ∣ cW w) :
    Titer w.length (cW w / (2 ^ w.length - 3 ^ onesW w)) =
      cW w / (2 ^ w.length - 3 ^ onesW w) := by
  have hlen : 0 < w.length := by
    cases w with
    | nil => exact absurd h (by decide)
    | cons _ _ => exact Nat.succ_pos _
  have hDodd := cycle_D_odd hlen h
  have hDpos : 0 < 2 ^ w.length - 3 ^ onesW w := by omega
  obtain ⟨x, hx⟩ := hd
  have hxdef : cW w / (2 ^ w.length - 3 ^ onesW w) = x := by
    rw [hx, Nat.mul_div_cancel_left _ hDpos]
  rw [hxdef]
  have key : ∀ j, cW (rotN j w) = (2 ^ w.length - 3 ^ onesW w) * Titer j x := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [rotN_succ, wt_succ, ← TD_scale hDodd, ← ih]
      have h' : 3 ^ onesW (rotN j w) < 2 ^ (rotN j w).length := by
        rw [onesW_rotN, length_rotN]; exact h
      have := TD_cW_rot1 (rotN j w) h'
      rw [onesW_rotN, length_rotN] at this
      exact this.symm
  have hp := key w.length
  rw [rotN_length, hx] at hp
  exact (Nat.eq_of_mul_eq_mul_left hDpos hp).symm

/-- Brücke zur Collatz-Bahn: c-Wert und Einsen des Paritätsvektors. -/
theorem cW_parVec : ∀ k n, cW (parVec k n) = cT k n ∧ onesW (parVec k n) = oddsT k n := by
  intro k
  induction k with
  | zero => intro n; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro n
    obtain ⟨h1, h2⟩ := ih (T n)
    show (if (n % 2 == 1) then 3 ^ onesW (parVec k (T n)) else 0) + 2 * cW (parVec k (T n)) =
        (if n % 2 = 1 then 3 ^ oddsT k (T n) else 0) + 2 * cT k (T n) ∧
      (if (n % 2 == 1) then 1 else 0) + onesW (parVec k (T n)) =
        (if n % 2 = 1 then 1 else 0) + oddsT k (T n)
    rw [h1, h2]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> rw [hn] <;> exact ⟨rfl, rfl⟩

/-- **Satz 147 (d): Umkehrung.** Für jeden `3n+1`-Zyklus der Länge `p` teilt
`D = 2^p − 3^O` den c-Wert seines Paritätsworts. -/
theorem dvd_of_cycle {x p : Nat} (hc : Titer p x = x) :
    (2 ^ p - 3 ^ onesW (parVec p x)) ∣ cW (parVec p x) := by
  obtain ⟨h1, h2⟩ := cW_parVec p x
  rw [h1, h2, ← cycle_equation hc]
  exact ⟨x, Nat.mul_comm _ _⟩

/-- Beispiel: Für `w = [1, 0]` ist `D = 1`, `c = 1`, also der Zyklus durch `1`. -/
example : cW [true, false] = 1 ∧ 2 ^ 2 - 3 ^ onesW [true, false] = 1 := by decide

end Collatz
