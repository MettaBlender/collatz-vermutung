import Collatz.Terras

/-!
# Satz 102: Paritätswechsel-Bilanz mod 4

Ein Bahnglied `x` ist genau dann `≡ 1 (mod 4)`, wenn `x` ungerade und `T(x)` gerade ist
(Wechsel ungerade → gerade), und genau dann `≡ 2 (mod 4)`, wenn `x` gerade und `T(x)`
ungerade ist (Wechsel gerade → ungerade). Für jedes Bahnstück der Länge `k` gilt daher die
Teleskop-Identität

  `#{j < k : x_j ≡ 1 (4)} + [x_k ungerade] = #{j < k : x_j ≡ 2 (4)} + [x_0 ungerade]`.

Für einen Zyklus `T^p(n) = n` folgt: **Es gibt genau gleich viele Glieder `≡ 1 (mod 4)`
wie Glieder `≡ 2 (mod 4)`**, und beide Anzahlen sind die Anzahl `k` der ungeraden Läufe
(Blöcke) des Zyklus. Die übrigen `O − k` ungeraden Glieder sind `≡ 3 (mod 4)`, die übrigen
`E − k` geraden Glieder `≡ 0 (mod 4)`.
-/

namespace Collatz

/-- Anzahl der `j < k` mit `T^j(n) ≡ r (mod 4)`. -/
def cntMod4 (r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 4 = r then 1 else 0) + cntMod4 r k (T n)

/-- Ein Schritt der Teleskop-Identität. -/
theorem mod4_step (x : Nat) :
    (if x % 4 = 1 then 1 else 0) + (if T x % 2 = 1 then 1 else 0)
      = (if x % 4 = 2 then 1 else 0) + (if x % 2 = 1 then 1 else 0) := by
  have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · have hT : T x = x / 2 := by unfold T; rw [if_pos (by omega)]
    have : T x % 2 = 0 := by rw [hT]; omega
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
    have : T x % 2 = 0 := by rw [hT]; omega
    rw [if_pos h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · have hT : T x = x / 2 := by unfold T; rw [if_pos (by omega)]
    have : T x % 2 = 1 := by rw [hT]; omega
    rw [if_neg (by omega), if_pos this, if_pos h, if_neg (by omega)]
  · have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
    have : T x % 2 = 1 := by rw [hT]; omega
    rw [if_neg (by omega), if_pos this, if_neg (by omega), if_pos (by omega)]

/-- Teleskop-Identität für jedes Bahnstück. -/
theorem mod4_balance : ∀ k n,
    cntMod4 1 k n + (if Titer k n % 2 = 1 then 1 else 0)
      = cntMod4 2 k n + (if n % 2 = 1 then 1 else 0) := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    have e1 : cntMod4 1 (k + 1) n = (if n % 4 = 1 then 1 else 0) + cntMod4 1 k (T n) := rfl
    have e2 : cntMod4 2 (k + 1) n = (if n % 4 = 2 then 1 else 0) + cntMod4 2 k (T n) := rfl
    have e3 : Titer (k + 1) n = Titer k (T n) := rfl
    have h := ih (T n)
    have s := mod4_step n
    rw [e1, e2, e3]
    omega

/-- **Satz 102.** In jedem T-Zyklus gibt es gleich viele Glieder `≡ 1 (mod 4)`
wie Glieder `≡ 2 (mod 4)`. -/
theorem cycle_mod4_balance {n p : Nat} (hc : Titer p n = n) :
    cntMod4 1 p n = cntMod4 2 p n := by
  have h := mod4_balance p n
  rw [hc] at h
  omega

end Collatz
