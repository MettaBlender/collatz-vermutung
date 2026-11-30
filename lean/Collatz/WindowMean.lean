import Collatz.BarrierRun
import Collatz.CycleShift

/-!
# Satz 109: Fenster-Mittel im Zyklus

Für jedes Fenster der Länge `w` zählt `oddsT w x` die ungeraden Schritte unter
`x, T x, …, T^(w-1) x`. Summiert man das über alle `p` Startpunkte eines Zyklus, wird
jeder ungerade Schritt genau `w`-mal gezählt:

  `Σ_{x im Zyklus} oddsT w x = w · O`   (für jedes `w`).

Im Mittel enthält ein Fenster also genau `w·O/p` ungerade Schritte. Zusammen mit
Satz 101 (`3^(o) · 2^O ≤ 2^w · 2^p` für jedes Fenster) heisst das: Die Fenster mit
überdurchschnittlich vielen ungeraden Schritten sind durch die Grössenbedingung
beschränkt, und der Durchschnitt ist exakt festgelegt.

Beweis: `oddsT (w+1) x = [x ungerade] + oddsT w (T x)` und Verschiebungs-Invarianz
(Satz 103). Ehrlich: eine exakte Zählidentität, kein Ausschluss.
-/

namespace Collatz

/-- `oddsT p n` ist die Bahnsumme der Ungerade-Indikatoren. -/
theorem oddsT_eq_orbitSum : ∀ k n,
    oddsT k n = orbitSumT (fun x => if x % 2 = 1 then 1 else 0) k n := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    show (if n % 2 = 1 then 1 else 0) + oddsT k (T n)
      = (if n % 2 = 1 then 1 else 0) + orbitSumT (fun x => if x % 2 = 1 then 1 else 0) k (T n)
    rw [ih]

/-- **Satz 109.** In jedem T-Zyklus ist die Summe der Fenster-Zählungen `w · O`. -/
theorem cycle_window_mean {n p : Nat} (hc : Titer p n = n) : ∀ w,
    orbitSumT (fun x => oddsT w x) p n = w * oddsT p n := by
  intro w
  induction w with
  | zero =>
    have : ∀ k m, orbitSumT (fun x => oddsT 0 x) k m = 0 := by
      intro k; induction k with
      | zero => intro m; rfl
      | succ k ih => intro m; show oddsT 0 m + _ = 0; rw [ih]; rfl
    rw [this]; simp
  | succ w ih =>
    have e : (fun x => oddsT (w + 1) x)
        = (fun x => (if x % 2 = 1 then 1 else 0) + (fun y => oddsT w y) (T x)) := by
      funext x; rfl
    rw [e, orbitSumT_add, cycle_shift (fun y => oddsT w y) hc, ih,
      ← oddsT_eq_orbitSum, Nat.succ_mul]
    omega

end Collatz
