import Collatz.CycleMinMod32

/-!
# Satz 131: Das Minimum eines nichttrivialen Zyklus liegt in 13 von 128 Restklassen

Ist `m ≥ 2` das kleinste Glied seiner Bahn, so gilt nach Satz 130 `m ≡ 7, 15, 27, 31 (mod 32)`.
Modulo 64 fällt nichts weg, modulo 128 aber drei der 16 Hochhebungen:
* `m = 128t + 7`  (Paritäten 1,1,1,0,1,0,0): `T⁷(m) = 81t + 5 < m`,
* `m = 128t + 15` (Paritäten 1,1,1,1,0,0,0): `T⁷(m) = 81t + 10 < m`,
* `m = 128t + 59` (Paritäten 1,1,0,1,1,0,0): `T⁷(m) = 81t + 38 < m`.
Es bleiben `m mod 128 ∈ {27, 31, 39, 47, 63, 71, 79, 91, 95, 103, 111, 123, 127}`.
-/

namespace Collatz

private theorem cm128_T_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T; rw [if_pos h]

private theorem cm128_T_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; rw [if_neg (by omega)]

theorem cycle_min_mod128 {m : Nat} (hm : 2 ≤ m) (hmin : ∀ j, m ≤ Titer j m) :
    m % 128 ≠ 7 ∧ m % 128 ≠ 15 ∧ m % 128 ≠ 59 ∧
      (m % 32 = 7 ∨ m % 32 = 15 ∨ m % 32 = 27 ∨ m % 32 = 31) := by
  have h32 := cycle_min_mod32 hm hmin
  have h7 : m ≤ T (T (T (T (T (T (T m)))))) := hmin 7
  refine ⟨?_, ?_, ?_, h32⟩
  · intro hr
    rw [cm128_T_odd (n := m) (by omega)] at h7
    generalize ha : (3 * m + 1) / 2 = a at h7
    rw [cm128_T_odd (n := a) (by omega)] at h7
    generalize hb : (3 * a + 1) / 2 = b at h7
    rw [cm128_T_odd (n := b) (by omega)] at h7
    generalize hc : (3 * b + 1) / 2 = c at h7
    rw [cm128_T_even (n := c) (by omega)] at h7
    generalize hd : c / 2 = d at h7
    rw [cm128_T_odd (n := d) (by omega)] at h7
    generalize he : (3 * d + 1) / 2 = e at h7
    rw [cm128_T_even (n := e) (by omega)] at h7
    generalize hf : e / 2 = f at h7
    rw [cm128_T_even (n := f) (by omega)] at h7
    omega
  · intro hr
    rw [cm128_T_odd (n := m) (by omega)] at h7
    generalize ha : (3 * m + 1) / 2 = a at h7
    rw [cm128_T_odd (n := a) (by omega)] at h7
    generalize hb : (3 * a + 1) / 2 = b at h7
    rw [cm128_T_odd (n := b) (by omega)] at h7
    generalize hc : (3 * b + 1) / 2 = c at h7
    rw [cm128_T_odd (n := c) (by omega)] at h7
    generalize hd : (3 * c + 1) / 2 = d at h7
    rw [cm128_T_even (n := d) (by omega)] at h7
    generalize he : d / 2 = e at h7
    rw [cm128_T_even (n := e) (by omega)] at h7
    generalize hf : e / 2 = f at h7
    rw [cm128_T_even (n := f) (by omega)] at h7
    omega
  · intro hr
    rw [cm128_T_odd (n := m) (by omega)] at h7
    generalize ha : (3 * m + 1) / 2 = a at h7
    rw [cm128_T_odd (n := a) (by omega)] at h7
    generalize hb : (3 * a + 1) / 2 = b at h7
    rw [cm128_T_even (n := b) (by omega)] at h7
    generalize hc : b / 2 = c at h7
    rw [cm128_T_odd (n := c) (by omega)] at h7
    generalize hd : (3 * c + 1) / 2 = d at h7
    rw [cm128_T_odd (n := d) (by omega)] at h7
    generalize he : (3 * d + 1) / 2 = e at h7
    rw [cm128_T_even (n := e) (by omega)] at h7
    generalize hf : e / 2 = f at h7
    rw [cm128_T_even (n := f) (by omega)] at h7
    omega

end Collatz
