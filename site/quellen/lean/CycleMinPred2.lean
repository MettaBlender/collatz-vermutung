import Collatz.CycleMinPred

/-!
# Satz 127: Der Vor-Vorgänger des Zyklenminimums

Ist `m` das Minimum eines Zyklus der Länge `p ≥ 2`, so ist der Vorgänger von `m`
gleich `2m` (Satz 126). Für das Glied davor gibt es genau zwei Möglichkeiten:
entweder `4m` (gerader Schritt) oder die ungerade Zahl `y` mit `3y + 1 = 4m`
(ungerader Schritt), letzteres nur wenn `m ≡ 1 (mod 3)`.
-/

namespace Collatz

theorem cycle_min_pred2 {m p : Nat} (hm : 1 ≤ m) (hp : 2 ≤ p) (hc : Titer p m = m)
    (hmin : ∀ j, m ≤ Titer j m) :
    Titer (p - 2) m = 4 * m ∨
      (Titer (p - 2) m % 2 = 1 ∧ 3 * Titer (p - 2) m + 1 = 4 * m ∧ m % 3 = 1) := by
  have h1 := cycle_min_pred hm (by omega) hc hmin
  have hT : T (Titer (p - 2) m) = 2 * m := by
    rw [← Titer_succ', show p - 2 + 1 = p - 1 by omega, h1]
  generalize Titer (p - 2) m = y at hT ⊢
  unfold T at hT
  by_cases h : y % 2 = 0
  · rw [if_pos h] at hT; exact Or.inl (by omega)
  · rw [if_neg h] at hT
    exact Or.inr ⟨by omega, by omega, by omega⟩

end Collatz
