import Collatz.CycleShift

/-!
# Satz 104: Bilanz mod 8

Mit der Verschiebungs-Invarianz (Satz 103) für `g(x) = [x ≡ 0 (mod 4)]`:
Es ist `T(x) ≡ 0 (mod 4)` genau dann, wenn `x ≡ 0 (mod 8)` (gerader Schritt) oder
`x ≡ 5 (mod 8)` (ungerader Schritt, `3x+1 ≡ 0 mod 8`). Andererseits zerfällt
`x ≡ 0 (mod 4)` in `x ≡ 0` und `x ≡ 4 (mod 8)`. Also gilt in jedem Zyklus

  `#{x ≡ 4 (mod 8)} = #{x ≡ 5 (mod 8)}`.

Das ist die nächste Stufe nach Satz 102 (`#{≡ 2 mod 4} = #{≡ 1 mod 4}`): Glieder mit
genau zwei Faktoren 2 sind genauso häufig wie ungerade Glieder, nach denen mindestens
zwei Halbierungen folgen.
-/

namespace Collatz

/-- Bahnsummen sind additiv. -/
theorem orbitSumT_add (f g : Nat → Nat) : ∀ k n,
    orbitSumT (fun x => f x + g x) k n = orbitSumT f k n + orbitSumT g k n := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    show f n + g n + orbitSumT (fun x => f x + g x) k (T n)
      = (f n + orbitSumT f k (T n)) + (g n + orbitSumT g k (T n))
    rw [ih]; omega

theorem mod4_zero_split (x : Nat) :
    (if x % 4 = 0 then 1 else 0) = (if x % 8 = 0 then 1 else 0) + (if x % 8 = 4 then 1 else 0) := by
  have h8 : x % 8 < 8 := Nat.mod_lt _ (by decide)
  have : x % 4 = x % 8 % 4 := by omega
  by_cases a : x % 8 = 0
  · rw [if_pos (by omega), if_pos a, if_neg (by omega)]
  · by_cases b : x % 8 = 4
    · rw [if_pos (by omega), if_neg a, if_pos b]
    · rw [if_neg (by omega), if_neg a, if_neg b]

theorem T_mod4_zero (x : Nat) :
    (if T x % 4 = 0 then 1 else 0) = (if x % 8 = 0 then 1 else 0) + (if x % 8 = 5 then 1 else 0) := by
  by_cases hx : x % 2 = 0
  · have hT : T x = x / 2 := by unfold T; rw [if_pos hx]
    by_cases a : x % 8 = 0
    · rw [if_pos (by rw [hT]; omega), if_pos a, if_neg (by omega)]
    · rw [if_neg (by rw [hT]; omega), if_neg a, if_neg (by omega)]
  · have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg hx]
    by_cases b : x % 8 = 5
    · rw [if_pos (by rw [hT]; omega), if_neg (by omega), if_pos b]
    · rw [if_neg (by rw [hT]; omega), if_neg (by omega), if_neg b]

/-- **Satz 104.** In jedem T-Zyklus gibt es gleich viele Glieder `≡ 4 (mod 8)` wie
Glieder `≡ 5 (mod 8)`. -/
theorem cycle_mod8_balance {n p : Nat} (hc : Titer p n = n) :
    orbitSumT (fun x => if x % 8 = 4 then 1 else 0) p n
      = orbitSumT (fun x => if x % 8 = 5 then 1 else 0) p n := by
  have h := cycle_shift (fun x => if x % 4 = 0 then 1 else 0) hc
  have e1 : (fun x => (fun x => if x % 4 = 0 then 1 else 0) (T x))
      = (fun x => (if x % 8 = 0 then 1 else 0) + (if x % 8 = 5 then 1 else 0)) := by
    funext x; exact T_mod4_zero x
  have e2 : (fun x => if x % 4 = 0 then 1 else 0)
      = (fun x => (if x % 8 = 0 then 1 else 0) + (if x % 8 = 4 then 1 else 0)) := by
    funext x; exact mod4_zero_split x
  rw [e1, e2, orbitSumT_add, orbitSumT_add] at h
  omega

end Collatz
