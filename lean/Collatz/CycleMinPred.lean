import Collatz.CoeffStopping

/-!
# Satz 126: Der Vorgänger des Zyklenminimums ist sein Doppeltes

Ist `m ≥ 1` das kleinste Glied eines Zyklus der Länge `p ≥ 1`, so ist das
Glied unmittelbar davor genau `2m`. Denn der Vorgänger `y` erfüllt `T(y) = m`
und `y ≥ m`; wäre `y` ungerade, so wäre `m = (3y+1)/2 > y ≥ m`.
Also ist `y` gerade und `y = 2m`. Insbesondere enthält jeder Zyklus mit
Minimum `m` auch `2m`, und der Schritt vor dem Minimum ist stets ein
Halbierungsschritt.
-/

namespace Collatz

theorem cycle_min_pred {m p : Nat} (hm : 1 ≤ m) (hp : 1 ≤ p) (hc : Titer p m = m)
    (hmin : ∀ j, m ≤ Titer j m) : Titer (p - 1) m = 2 * m := by
  have hT : T (Titer (p - 1) m) = m := by
    rw [← Titer_succ', Nat.sub_add_cancel hp, hc]
  have hy := hmin (p - 1)
  generalize Titer (p - 1) m = y at hT hy ⊢
  unfold T at hT
  by_cases h : y % 2 = 0
  · rw [if_pos h] at hT
    omega
  · rw [if_neg h] at hT
    omega

end Collatz
