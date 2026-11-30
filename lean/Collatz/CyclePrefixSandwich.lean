import Collatz.MaxPrefix
import Collatz.MinPrefix

/-!
# Satz 114: Zyklus-Sandwich aus den Präfix-Bedingungen

Wendet man die Präfix-Bedingungen (Sätze 112 und 113) auf die *ganze* Periode an, erhält man
für jeden T-Zyklus der Länge `p` mit `O` ungeraden und `E = p − O` geraden Schritten:

* vom Maximum `M` aus (`T^p M = M`):  `3^O ≤ 2^p`;
* von **jedem** Zyklusglied `x` aus (`T^p x = x`, Satz 113 mit `w = p`):
  `2^p · (x + 1) ≤ 3^O · (x + 2^E)`.

Da `(x + 2^E)/(x + 1)` in `x` fällt, ist die zweite Schranke beim Maximum `M` am schärfsten:
`3^O ≤ 2^p ≤ 3^O · (M + 2^E)/(M + 1)`. Für Zyklusglieder weit über `2^E` muss `2^p` also
extrem nahe an `3^O` liegen. Genau diese Nähe misst die Theorie der Linearformen in Logarithmen (Baker).
Ehrlich: ein Sandwich, kein Ausschluss; das Schliessen der Lücke braucht Baker-Schranken.
-/

namespace Collatz

/-- **Satz 114 (oben).** Vom Zyklusmaximum aus: `3^O ≤ 2^p`. -/
theorem cycle_max_bound {M p : Nat} (hM : 1 ≤ M) (hmax : ∀ j, Titer j M ≤ M) :
    3 ^ oddsT p M ≤ 2 ^ p :=
  max_prefix hM hmax p

/-- **Satz 114 (unten).** Für jedes Zyklusglied: `2^p (x+1) ≤ 3^O (x + 2^E)`. -/
theorem cycle_affine_bound {x p : Nat} (hc : Titer p x = x) :
    2 ^ p * (x + 1) ≤ 3 ^ oddsT p x * (x + 2 ^ (p - oddsT p x)) := by
  have h := affine_upper p x
  rw [hc] at h
  exact h

end Collatz
