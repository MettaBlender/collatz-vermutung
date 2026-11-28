import Mathlib
import CollatzM.CycleGap

/-!
# Satz 89 (BEDINGT auf ein zitiertes Axiom): Polynomiale Schranke für das Zyklus-Minimum

## Das Axiom (kein Beweis in diesem Repository!)

`rhin_simons_de_weger` ist **kein** in Lean bewiesener Satz, sondern ein wörtlich
übernommenes, publiziertes Resultat aus der Theorie der Linearformen in Logarithmen:

* L. Simons, B. de Weger, *Theoretical and computational bounds for m-cycles of the
  3n+1 problem*, Acta Arithmetica 117 (2005), 51–70, **Lemma 12**:
  `Λ > e^{−13.3 (0.46057 + log K)}`, wobei `Λ = (K+L) log 2 − K log 3 > 0`,
  `K` = Anzahl ungerader, `L` = Anzahl gerader Glieder.
  Beweis dort: Anwendung der Proposition auf S. 160 von
* G. Rhin, *Approximants de Padé et mesures effectives d'irrationalité*,
  Séminaire de Théorie des Nombres, Paris 1985–86, Progress in Mathematics 71 (1987),
  155–164.

In unserer Notation ist `O = K` (ungerade Schritte) und `L = K + L_SdW` (alle Schritte).
Die Konstante `0.46057 ≈ log(log 3 / log 2)`. Numerische Kontrolle (kein Beweis):
für alle `O ≤ 200000` mit kleinstem zulässigem `L` hält die Ungleichung mit Faktor ≥ 131.

Jeder Satz, der dieses Axiom benutzt, ist nur **bedingt** bewiesen; `#print axioms`
zeigt es an.
-/

namespace CollatzM

open Real

/-- Zitiertes Axiom: Simons–de Weger (2005), Lemma 12, nach Rhin (1987). -/
axiom rhin_simons_de_weger (O L : ℕ) (hO : 1 ≤ O) (hpos : 3 ^ O < 2 ^ L) :
    Real.exp (-(133 / 10 : ℝ) * (46057 / 100000 + Real.log O))
      < (L : ℝ) * Real.log 2 - O * Real.log 3

/-- Satz 89 (bedingt auf `rhin_simons_de_weger`): Für einen k-Block-Zyklus mit
Minimum `μ`, `O` ungeraden und `L` Schritten (Hypothese aus Satz 77b) gilt
`μ < O · e^{13.3 (0.46057 + log O)} ≈ 458 · O^{14.3}`. -/
theorem cycle_min_poly (O L k μ : ℕ) (hO : 1 ≤ O) (hk : k ≤ O) (hμ : 1 ≤ μ)
    (hpos : 3 ^ O < 2 ^ L) (h : 2 ^ L * μ ^ k < 3 ^ O * (μ + 1) ^ k) :
    (μ : ℝ) < O * Real.exp ((133 / 10 : ℝ) * (46057 / 100000 + Real.log O)) := by
  have hμr : (0 : ℝ) < μ := by exact_mod_cast hμ
  have r := rhin_simons_de_weger O L hO hpos
  have g := cycle_gap O L k μ hk hμ h
  set X : ℝ := (133 / 10 : ℝ) * (46057 / 100000 + Real.log O) with hX
  have hneg : -(133 / 10 : ℝ) * (46057 / 100000 + Real.log O) = -X := by rw [hX]; ring
  rw [hneg, Real.exp_neg] at r
  have hc : (Real.exp X)⁻¹ < (O : ℝ) / μ := lt_trans r g
  have he : 0 < Real.exp X := Real.exp_pos X
  rw [inv_lt_iff_one_lt_mul₀ he, div_mul_eq_mul_div, one_lt_div hμr] at hc
  linarith [mul_comm (O : ℝ) (Real.exp X)]

end CollatzM
