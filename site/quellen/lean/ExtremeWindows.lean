import Collatz.CycleWindow
import Collatz.PlusOneGrowth

/-!
# Satz 116: Abstiegs- und Aufstiegsfenster zwischen den Bahnextremen

Ein Zyklus zerfällt in zwei Bögen: den **Abstieg** vom Maximum `M` zum Minimum `μ`
(Länge `w`, `o` ungerade Schritte) und den **Aufstieg** von `μ` zurück zu `M`
(Länge `w'`, `o'` ungerade Schritte). Für jeden Bogen gilt eine scharfe Schranke:

* Abstieg (Satz 101): `3^o · M ≤ 2^w · μ`, also `M/μ ≤ 2^w / 3^o`.
* Aufstieg (Satz 111): `2^o' · (M + 1) ≤ 3^o' · (μ + 1)`, also `(M+1)/(μ+1) ≤ (3/2)^o'`.

Multipliziert:
`3^o · 2^o' · M · (M + 1) ≤ 2^w · 3^o' · μ · (μ + 1)`.

Die Spreizung `M/μ` wird also von **beiden** Bögen gleichzeitig begrenzt: der Abstieg muss
genug gerade Schritte haben, der Aufstieg genug ungerade. Ehrlich: notwendige Bedingungen,
kein Ausschluss; zusammen mit Satz 114 bleibt die Baker-Lücke.
-/

namespace Collatz

/-- **Satz 116a.** Abstiegsfenster: endet ein Fenster ab `M` in `μ`, dann `3^o·M ≤ 2^w·μ`. -/
theorem descent_window {M μ w : Nat} (hend : Titer w M = μ) :
    3 ^ oddsT w M * M ≤ 2 ^ w * μ := by
  have h := window_growth w M
  rw [hend] at h
  exact h

/-- **Satz 116b.** Aufstiegsfenster: endet ein Fenster ab `μ` in `M`, dann
`2^o·(M+1) ≤ 3^o·(μ+1)`. -/
theorem ascent_window {M μ w : Nat} (hend : Titer w μ = M) :
    2 ^ oddsT w μ * (M + 1) ≤ 3 ^ oddsT w μ * (μ + 1) := by
  have h := plus_one_growth w μ
  rw [hend] at h
  exact h

/-- **Satz 116c.** Beide Bögen zusammen begrenzen die Spreizung. -/
theorem spread_split {M μ w w' : Nat} (hd : Titer w M = μ) (ha : Titer w' μ = M) :
    (3 ^ oddsT w M * M) * (2 ^ oddsT w' μ * (M + 1)) ≤
      (2 ^ w * μ) * (3 ^ oddsT w' μ * (μ + 1)) :=
  Nat.mul_le_mul (descent_window hd) (ascent_window ha)

end Collatz
