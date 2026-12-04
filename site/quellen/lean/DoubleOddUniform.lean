import Collatz.DoubleOddDensity
import Collatz.OddDensityUniform

/-!
# Satz 160: Doppel-Aufstiege in jedem Anfangsstück, verschärft und ohne Auswahlaxiom

Satz 64 zeigte: Ab dem kleinsten Glied `m ≥ 2^27` eines Gegenbeispiels beginnt unter den ersten `J`
Schritten an mindestens `J/4 - 1` Stellen ein Doppel-Aufstieg (zwei ungerade Schritte direkt
hintereinander). Er benutzte die Dichte `5/8` und das Auswahlaxiom.

Mit der schärferen Dichte `306/485` aus Satz 159 und der Lauf-Kombinatorik
`2 · o ≤ J + d + 1` (hier neu und ohne Auswahlaxiom bewiesen) folgt für jedes Bahnminimum `m ≥ 2`:

  `127 · J ≤ 485 · (d + 1)`,

also mindestens `26.18 %` Doppel-Aufstiege statt `25 %`. Die Grenze dieser Methode ist
`2/log₂ 3 − 1 = 26.19 %`.
-/

namespace Collatz

private theorem du_par (i n : Nat) (h : Titer i n % 2 = 1) : nthPar i n = true := by
  unfold nthPar; rw [h]; rfl

private theorem du_npar (i n : Nat) (h : Titer i n % 2 = 0) : nthPar i n = false := by
  unfold nthPar; rw [h]; rfl

/-- Lauf-Kombinatorik ohne Auswahlaxiom. -/
theorem dd_step_cf (j n : Nat) :
    2 * oddsT (j + 1) n ≤ j + doCnt n 0 j + (if Titer j n % 2 = 1 then 1 else 0) + 1 := by
  induction j with
  | zero =>
    rw [oddsT_succ 0 n]
    show 2 * (0 + (if Titer 0 n % 2 = 1 then 1 else 0)) ≤
      0 + 0 + (if Titer 0 n % 2 = 1 then 1 else 0) + 1
    rcases Nat.mod_two_eq_zero_or_one (Titer 0 n) with h | h
    · rw [if_neg (by omega)]; exact Nat.zero_le _
    · rw [if_pos h]; exact Nat.le_refl _
  | succ j ih =>
    rw [oddsT_succ (j + 1) n]
    show 2 * (oddsT (j + 1) n + (if Titer (j + 1) n % 2 = 1 then 1 else 0)) ≤
      j + 1 + (doCnt n 0 j +
        (if nthPar (0 + j) n = true ∧ nthPar (0 + j + 1) n = true then 1 else 0)) +
        (if Titer (j + 1) n % 2 = 1 then 1 else 0) + 1
    rw [Nat.zero_add]
    rcases Nat.mod_two_eq_zero_or_one (Titer j n) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (Titer (j + 1) n) with h2 | h2
    · rw [if_neg (by omega)] at ih
      rw [if_neg (by omega), if_neg (by rw [du_npar j n h1]; exact fun h => Bool.false_ne_true h.1)]
      omega
    · rw [if_neg (by omega)] at ih
      rw [if_pos h2, if_neg (by rw [du_npar j n h1]; exact fun h => Bool.false_ne_true h.1)]
      omega
    · rw [if_pos h1] at ih
      rw [if_neg (by omega),
        if_neg (by rw [du_npar (j + 1) n h2]; exact fun h => Bool.false_ne_true h.2)]
      omega
    · rw [if_pos h1] at ih
      rw [if_pos h2, if_pos ⟨du_par j n h1, du_par (j + 1) n h2⟩]
      omega

theorem odds_le_double_odd_cf (J n : Nat) : 2 * oddsT J n ≤ J + doCnt n 0 J + 1 := by
  cases J with
  | zero => show 2 * 0 ≤ 0 + 0 + 1; exact Nat.zero_le _
  | succ j =>
    have h := dd_step_cf j n
    have hm := doCnt_mono n 0 (show j ≤ j + 1 by omega)
    rcases Nat.mod_two_eq_zero_or_one (Titer j n) with h1 | h1
    · rw [if_neg (by omega)] at h; omega
    · rw [if_pos h1] at h
      -- an ungeradem Ende: doCnt(j+1) ≥ doCnt j, und 2o ≤ j + d + 2 ≤ (j+1) + d(j+1) + 1
      omega

/-- **Satz 160.** Für jedes Bahnminimum `m ≥ 2` und jedes `J`: `127·J ≤ 485·(d + 1)`, wobei `d`
die Zahl der Doppel-Aufstiege unter den ersten `J` Schritten ist. -/
theorem orbitMin_double_odd_uniform {m : Nat} (h2 : 2 ≤ m) (hmin : IsOrbitMin m) (J : Nat) :
    127 * J ≤ 485 * (doCnt m 0 J + 1) := by
  have hd := orbitMin_density_linear h2 hmin J
  have hc := odds_le_double_odd_cf J m
  omega

end Collatz
