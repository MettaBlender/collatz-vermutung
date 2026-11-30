import Collatz.WindowDichotomy

/-!
# Satz 118: Festgenagelte Zyklenlänge

Wendet man die Vorzeichen-Dichotomie (Satz 117) auf das ganze Periodenfenster an, ist das
Fenster gleichzeitig fallend und steigend (`T^p x = x`). Hat der Zyklus ein Glied `x ≥ 2^E`
(`E = p − O` gerade Schritte), so folgt

  `3^O ≤ 2^p ≤ 2 · 3^O`,

d. h. `p` ist durch `O` schon bis auf eins festgelegt: `p = ⌈O · log₂ 3⌉` (bzw. `2^p = 3^O`,
was nur für `O = p = 0` möglich ist). Für jeden nichttrivialen Zyklus mit einem Glied
`≥ 2^E` ist die Zahl der geraden Schritte also durch die der ungeraden bestimmt.
Ehrlich: notwendige Bedingung, kein Ausschluss.
-/

namespace Collatz

/-- **Satz 118.** Ein Zyklus mit einem Glied `x ≥ 2^E` hat `3^O ≤ 2^p ≤ 2·3^O`. -/
theorem cycle_pinned {x p : Nat} (hx1 : 1 ≤ x) (hc : Titer p x = x)
    (hx : 2 ^ (p - oddsT p x) ≤ x) :
    3 ^ oddsT p x ≤ 2 ^ p ∧ 2 ^ p ≤ 2 * 3 ^ oddsT p x := by
  refine ⟨falling_window (by rw [hc]; exact hx1) (by rw [hc]; exact Nat.le_refl _), ?_⟩
  exact rising_window (by rw [hc]; exact Nat.le_refl _) hx

end Collatz
