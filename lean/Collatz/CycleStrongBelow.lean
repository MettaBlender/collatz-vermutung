import Collatz.SmallestRepresentative

/-!
# Satz 137: Zyklen im stark kontrahierenden Bereich liegen unter `2^p`

Sei `T^p(x) = x` (ein Zyklus durch `x`, Länge `p`) mit `O = oddsT p x` ungeraden Schritten.
Aus Satz 135 folgt sofort:

* Gilt `3^O − 2^O < (2^p − 3^O)·2^O` (mit `3^O < 2^p`), so ist `x < 2^p`.
* Insbesondere bei `2·3^O ≤ 2^p` (stark kontrahierend).

Denn sonst wäre `x ≥ 2^p` und Satz 135 lieferte `T^p(x) < x`, im Widerspruch zu `T^p(x) = x`.

Vergleich: Satz 122 gibt `x < 3^O · 2^(p−O) = 2^p · (3/2)^O`. Im stark kontrahierenden
Bereich ist die neue Schranke also um den Faktor `(3/2)^O` schärfer. Ehrlich: Das schliesst
keinen Zyklus aus. Die dreifache Runde `1 → 2 → 1 → 2 → 1 → 2` (p = 6, O = 3, `2·27 ≤ 64`)
erfüllt die Voraussetzung, mit Gliedern `1, 2 < 64`.
-/

namespace Collatz

theorem cycle_below_two_pow {x p : Nat} (hc : Titer p x = x)
    (h3 : 3 ^ oddsT p x < 2 ^ p)
    (hD : 3 ^ oddsT p x < (2 ^ p - 3 ^ oddsT p x + 1) * 2 ^ oddsT p x) : x < 2 ^ p := by
  by_cases hx : 2 ^ p ≤ x
  · have := smallest_rep_descent h3 hD hx
    omega
  · omega

theorem cycle_strong_below {x p : Nat} (hc : Titer p x = x)
    (h3 : 2 * 3 ^ oddsT p x ≤ 2 ^ p) : x < 2 ^ p := by
  by_cases hx : 2 ^ p ≤ x
  · have := strong_contraction_descent h3 hx
    omega
  · omega

/-- Beispiel: Die dreifache triviale Runde erfüllt die Voraussetzung (kein Widerspruch). -/
example : Titer 6 1 = 1 ∧ 2 * 3 ^ oddsT 6 1 ≤ 2 ^ 6 := by decide

end Collatz
