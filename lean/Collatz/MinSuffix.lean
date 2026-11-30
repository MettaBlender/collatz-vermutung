import Collatz.CycleWindow
import Collatz.MinPrefix

/-!
# Satz 115: Suffix-Bedingungen an den Bahnextremen

Dual zu Satz 112 (Präfix am Maximum) und Satz 113 (Präfix am Minimum) betrachten wir
Fenster, die an einem Extremum **enden**.

* **Ende am Minimum.** Endet ein Fenster der Länge `w` ab `x` in `μ = T^w x ≥ 1` und gilt
  `μ ≤ x`, so ist `3^(oddsT w x) ≤ 2^w`. In einem Zyklus mit Minimum `μ` gilt das für jedes
  Fenster, das in `μ` endet: jedes Endstück der Paritätsfolge vor dem Minimum hat höchstens
  `w · log₃ 2 ≈ 0.63 w` ungerade Schritte.
* **Ende am Maximum.** Endet ein Fenster in `M = T^w x ≥ x`, so gilt
  `2^w · (M + 1) ≤ 3^(oddsT w x) · (M + 2^(w − oddsT w x))`.

Beweise: Satz 101 (Fensterwachstum) `3^o · x ≤ 2^w · T^w x` bzw. Satz 113 (affine obere
Schranke), dann Monotonie in `x`. Ehrlich: notwendige Bedingungen an Zyklen, kein Ausschluss.
-/

namespace Collatz

private theorem ms_Titer_add : ∀ (a b n : Nat), Titer (a + b) n = Titer b (Titer a n)
  | 0, b, n => by rw [Nat.zero_add]; rfl
  | a + 1, b, n => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show Titer (a + b) (T n) = Titer b (Titer a (T n))
    exact ms_Titer_add a b (T n)

/-- **Satz 115a.** Ein Fenster, das an einem kleineren Wert endet, ist „absteigend“. -/
theorem min_suffix {x μ w : Nat} (hμ : 1 ≤ μ) (hend : Titer w x = μ) (hle : μ ≤ x) :
    3 ^ oddsT w x ≤ 2 ^ w := by
  have hg := window_growth w x
  rw [hend] at hg
  have h1 : 3 ^ oddsT w x * μ ≤ 3 ^ oddsT w x * x := Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 hg) hμ

/-- **Satz 115b.** Zyklusform: jedes Fenster der Länge `w ≤ p`, das im Minimum endet. -/
theorem cycle_min_suffix {μ p w : Nat} (hμ : 1 ≤ μ) (hc : Titer p μ = μ)
    (hmin : ∀ j, μ ≤ Titer j μ) (hw : w ≤ p) :
    3 ^ oddsT w (Titer (p - w) μ) ≤ 2 ^ w := by
  apply min_suffix hμ _ (hmin (p - w))
  rw [← ms_Titer_add, show p - w + w = p by omega, hc]

/-- **Satz 115c.** Ein Fenster, das an einem grösseren Wert endet. -/
theorem max_suffix {x M w : Nat} (hend : Titer w x = M) (hle : x ≤ M) :
    2 ^ w * (M + 1) ≤ 3 ^ oddsT w x * (M + 2 ^ (w - oddsT w x)) := by
  have h := affine_upper w x
  rw [hend] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_right hle _))

end Collatz
