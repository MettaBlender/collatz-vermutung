import Collatz.CycleMinMod16

/-!
# Satz 129: Vom Bahnminimum aus steigt die Folge zweimal hintereinander

Ist `m ≥ 2` das kleinste Glied seiner Bahn (z. B. Minimum eines Zyklus), so sind
`m` und `T(m)` beide ungerade, und `T²(m) = (9m+5)/4`. Grund: Nach Satz 128 ist
`m ≡ 3 (mod 4)`, also `3m+1 ≡ 2 (mod 4)` und `T(m) = (3m+1)/2` ungerade.
-/

namespace Collatz

private theorem cmr_T_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; rw [if_neg (by omega)]

theorem cycle_min_rise {m : Nat} (hm : 2 ≤ m) (hmin : ∀ j, m ≤ Titer j m) :
    m % 2 = 1 ∧ Titer 1 m % 2 = 1 ∧ 4 * Titer 2 m = 9 * m + 5 := by
  have h4 := (cycle_min_mod16 hm hmin).1
  have e0 : m % 2 = 1 := by omega
  have t1 : Titer 1 m = (3 * m + 1) / 2 := cmr_T_odd e0
  have e1 : (3 * m + 1) / 2 % 2 = 1 := by omega
  have t2 : Titer 2 m = T ((3 * m + 1) / 2) := by
    show T (T m) = _; rw [cmr_T_odd e0]
  refine ⟨e0, by rw [t1]; exact e1, ?_⟩
  rw [t2, cmr_T_odd e1]; omega

end Collatz
