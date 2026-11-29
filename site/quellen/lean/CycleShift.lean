import Collatz.CycleMoments

/-!
# Satz 103: Verschiebungs-Invarianz und die Bilanz mod 6

**Verschiebungs-Invarianz.** Für jede Funktion `g` und jedes Bahnstück gilt die
Teleskop-Identität `Σ_{j<k} g(T x_j) + g(x_0) = Σ_{j<k} g(x_j) + g(x_k)`. In einem Zyklus
`T^p(n) = n` ist also `Σ g(T x) = Σ g(x)`: `T` permutiert die Glieder des Zyklus.

**Bilanz mod 6.** Mit `g(x) = [x ≡ 1 (mod 3)]`: Es ist `T(x) ≡ 1 (mod 3)` genau dann, wenn
`x ≡ 2 (mod 6)` (ein ungerader Schritt landet immer bei Rest 2 mod 3, ein gerader Schritt
`x ↦ x/2` bei Rest 1 genau für `x ≡ 2 mod 6`). Daher gilt in jedem Zyklus

  `#{x ≡ 2 (mod 6)} = #{x ≡ 1 (mod 3)} = #{x ≡ 1 (mod 6)} + #{x ≡ 4 (mod 6)}`.
-/

namespace Collatz

/-- Teleskop-Identität der Verschiebung. -/
theorem orbit_shift (g : Nat → Nat) : ∀ k n,
    orbitSumT (fun x => g (T x)) k n + g n = orbitSumT g k n + g (Titer k n) := by
  intro k
  induction k with
  | zero => intro n; simp [orbitSumT, Titer]
  | succ k ih =>
    intro n
    have e1 : orbitSumT (fun x => g (T x)) (k + 1) n
        = g (T n) + orbitSumT (fun x => g (T x)) k (T n) := rfl
    have e2 : orbitSumT g (k + 1) n = g n + orbitSumT g k (T n) := rfl
    have e3 : Titer (k + 1) n = Titer k (T n) := rfl
    have h := ih (T n)
    rw [e1, e2, e3]
    omega

/-- In einem Zyklus ist jede Bahnsumme verschiebungsinvariant. -/
theorem cycle_shift (g : Nat → Nat) {n p : Nat} (hc : Titer p n = n) :
    orbitSumT (fun x => g (T x)) p n = orbitSumT g p n := by
  have h := orbit_shift g p n
  rw [hc] at h
  omega

/-- `T(x) ≡ 1 (mod 3)` genau dann, wenn `x ≡ 2 (mod 6)`. -/
theorem T_mod3_one (x : Nat) :
    (if T x % 3 = 1 then 1 else 0) = (if x % 6 = 2 then 1 else 0) := by
  have h6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h
  · have hT : T x = x / 2 := by unfold T; rw [if_pos (by omega)]
    rw [if_neg (by rw [hT]; omega), if_neg (by omega)]
  · have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
    rw [if_neg (by rw [hT]; omega), if_neg (by omega)]
  · have hT : T x = x / 2 := by unfold T; rw [if_pos (by omega)]
    rw [if_pos (by rw [hT]; omega), if_pos h]
  · have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
    rw [if_neg (by rw [hT]; omega), if_neg (by omega)]
  · have hT : T x = x / 2 := by unfold T; rw [if_pos (by omega)]
    rw [if_neg (by rw [hT]; omega), if_neg (by omega)]
  · have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
    rw [if_neg (by rw [hT]; omega), if_neg (by omega)]

/-- **Satz 103.** In jedem T-Zyklus ist die Anzahl der Glieder `≡ 2 (mod 6)` gleich der
Anzahl der Glieder `≡ 1 (mod 3)`. -/
theorem cycle_mod6_balance {n p : Nat} (hc : Titer p n = n) :
    orbitSumT (fun x => if x % 6 = 2 then 1 else 0) p n
      = orbitSumT (fun x => if x % 3 = 1 then 1 else 0) p n := by
  have h := cycle_shift (fun x => if x % 3 = 1 then 1 else 0) hc
  have e : (fun x => (fun x => if x % 3 = 1 then 1 else 0) (T x))
      = (fun x => if x % 6 = 2 then 1 else 0) := by
    funext x; exact T_mod3_one x
  rw [e] at h
  exact h

end Collatz
