import Collatz.CycleMinMod16

/-!
# Satz 130: Das Minimum eines nichttrivialen Zyklus ist ≡ 7, 15, 27 oder 31 (mod 32)

Ist `m ≥ 2` das kleinste Glied seiner Bahn, so gilt nach Satz 128 schon `m ≡ 7, 11, 15 (mod 16)`.
Eine Stufe feiner fallen zwei weitere Klassen weg:
* `m = 32k + 11` ergibt die Paritätsfolge 1,1,0,1,0 und `T⁵(m) = 27k + 10 < m`,
* `m = 32k + 23` ergibt die Paritätsfolge 1,1,1,0,0 und `T⁵(m) = 27k + 20 < m`.
Es bleiben `m ≡ 7, 15, 27, 31 (mod 32)`: nur noch 4 von 32 Restklassen.
-/

namespace Collatz

private theorem cm32_T_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T; rw [if_pos h]

private theorem cm32_T_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; rw [if_neg (by omega)]

theorem cycle_min_mod32 {m : Nat} (hm : 2 ≤ m) (hmin : ∀ j, m ≤ Titer j m) :
    m % 32 = 7 ∨ m % 32 = 15 ∨ m % 32 = 27 ∨ m % 32 = 31 := by
  have h16 := cycle_min_mod16 hm hmin
  have h5 : m ≤ T (T (T (T (T m)))) := hmin 5
  by_cases c11 : m % 32 = 11
  · exfalso
    rw [cm32_T_odd (n := m) (by omega)] at h5
    generalize ha : (3 * m + 1) / 2 = a at h5
    rw [cm32_T_odd (n := a) (by omega)] at h5
    generalize hb : (3 * a + 1) / 2 = b at h5
    rw [cm32_T_even (n := b) (by omega)] at h5
    generalize hc : b / 2 = c at h5
    rw [cm32_T_odd (n := c) (by omega)] at h5
    generalize hd : (3 * c + 1) / 2 = d at h5
    rw [cm32_T_even (n := d) (by omega)] at h5
    omega
  · by_cases c23 : m % 32 = 23
    · exfalso
      rw [cm32_T_odd (n := m) (by omega)] at h5
      generalize ha : (3 * m + 1) / 2 = a at h5
      rw [cm32_T_odd (n := a) (by omega)] at h5
      generalize hb : (3 * a + 1) / 2 = b at h5
      rw [cm32_T_odd (n := b) (by omega)] at h5
      generalize hc : (3 * b + 1) / 2 = c at h5
      rw [cm32_T_even (n := c) (by omega)] at h5
      generalize hd : c / 2 = d at h5
      rw [cm32_T_even (n := d) (by omega)] at h5
      omega
    · by_cases h7 : m % 32 = 7
      · exact Or.inl h7
      · by_cases h15 : m % 32 = 15
        · exact Or.inr (Or.inl h15)
        · by_cases h27 : m % 32 = 27
          · exact Or.inr (Or.inr (Or.inl h27))
          · exact Or.inr (Or.inr (Or.inr (by omega)))

end Collatz
