import Collatz.WindowMean
import Collatz.CycleWindow

/-!
# Satz 110: Schubfach für Fenster im Zyklus

Aus dem exakten Fenster-Mittel (Satz 109) folgt per Schubfach: In jedem T-Zyklus der
Länge `p ≥ 1` mit `O ≥ 1` ungeraden Schritten gibt es für jede Fensterlänge `w`

* einen Startpunkt `i < p`, dessen Fenster **mindestens** den Durchschnitt hat:
  `w · O ≤ p · oddsT w (T^i n)`, und für dieses Fenster gilt zugleich die
  Grössenbedingung von Satz 101: `3^(oddsT w (T^i n)) · 2^O ≤ 2^w · 2^p`;
* einen Startpunkt `j < p`, dessen Fenster **höchstens** den Durchschnitt hat:
  `p · oddsT w (T^j n) ≤ w · O`.

Das ist die erste Verbindung der exakten 2-adischen Zählidentität (Satz 109) mit der
archimedischen Grössenungleichung (Satz 101) in einem einzigen Fenster.
Ehrlich: ein Werkzeug, kein Ausschluss von Zyklen.
-/

namespace Collatz

/-- Schubfach nach oben: eine Bahnsumme wird von `k`-mal einem ihrer Summanden erreicht. -/
theorem orbitSum_le_max (g : Nat → Nat) : ∀ k n, 1 ≤ k →
    ∃ i, i < k ∧ orbitSumT g k n ≤ k * g (Titer i n) := by
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n _
    cases k with
    | zero => exact ⟨0, by omega, by show g n + 0 ≤ 1 * g n; omega⟩
    | succ k =>
      obtain ⟨i, hi, h⟩ := ih (T n) (by omega)
      have e : orbitSumT g (k + 1 + 1) n = g n + orbitSumT g (k + 1) (T n) := rfl
      have e2 : Titer (i + 1) n = Titer i (T n) := rfl
      by_cases hc : g (Titer i (T n)) ≤ g n
      · refine ⟨0, by omega, ?_⟩
        have hm := Nat.mul_le_mul_left (k + 1) hc
        show orbitSumT g (k + 1 + 1) n ≤ (k + 1 + 1) * g n
        rw [e, Nat.succ_mul (k + 1)]
        generalize (k + 1) * g (Titer i (T n)) = a at h hm
        generalize (k + 1) * g n = b at hm ⊢
        omega
      · refine ⟨i + 1, by omega, ?_⟩
        rw [e, e2, Nat.succ_mul (k + 1)]
        generalize (k + 1) * g (Titer i (T n)) = a at h ⊢
        omega

/-- Schubfach nach unten: ein Summand ist höchstens der Durchschnitt. -/
theorem orbitSum_ge_min (g : Nat → Nat) : ∀ k n, 1 ≤ k →
    ∃ i, i < k ∧ k * g (Titer i n) ≤ orbitSumT g k n := by
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n _
    cases k with
    | zero => exact ⟨0, by omega, by show 1 * g n ≤ g n + 0; omega⟩
    | succ k =>
      obtain ⟨i, hi, h⟩ := ih (T n) (by omega)
      have e : orbitSumT g (k + 1 + 1) n = g n + orbitSumT g (k + 1) (T n) := rfl
      have e2 : Titer (i + 1) n = Titer i (T n) := rfl
      by_cases hc : g n ≤ g (Titer i (T n))
      · refine ⟨0, by omega, ?_⟩
        have hm := Nat.mul_le_mul_left (k + 1) hc
        show (k + 1 + 1) * g n ≤ orbitSumT g (k + 1 + 1) n
        rw [e, Nat.succ_mul (k + 1)]
        generalize (k + 1) * g (Titer i (T n)) = a at h hm
        generalize (k + 1) * g n = b at hm ⊢
        omega
      · refine ⟨i + 1, by omega, ?_⟩
        rw [e, e2, Nat.succ_mul (k + 1)]
        generalize (k + 1) * g (Titer i (T n)) = a at h ⊢
        omega

/-- **Satz 110 (oben).** Ein überdurchschnittliches Fenster, das zugleich die
Grössenbedingung erfüllt. -/
theorem cycle_window_above {n p : Nat} (hc : Titer p n = n) (hp : 1 ≤ p)
    (hO : 1 ≤ oddsT p n) (w : Nat) :
    ∃ i, i < p ∧ w * oddsT p n ≤ p * oddsT w (Titer i n) ∧
      3 ^ oddsT w (Titer i n) * 2 ^ oddsT p n ≤ 2 ^ w * 2 ^ p := by
  obtain ⟨i, hi, h⟩ := orbitSum_le_max (fun x => oddsT w x) p n hp
  rw [cycle_window_mean hc w] at h
  exact ⟨i, hi, h, cycle_window hc hO i w⟩

/-- **Satz 110 (unten).** Ein unterdurchschnittliches Fenster. -/
theorem cycle_window_below {n p : Nat} (hc : Titer p n = n) (hp : 1 ≤ p) (w : Nat) :
    ∃ j, j < p ∧ p * oddsT w (Titer j n) ≤ w * oddsT p n := by
  obtain ⟨j, hj, h⟩ := orbitSum_ge_min (fun x => oddsT w x) p n hp
  rw [cycle_window_mean hc w] at h
  exact ⟨j, hj, h⟩

end Collatz
