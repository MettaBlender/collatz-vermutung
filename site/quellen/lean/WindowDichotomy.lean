import Collatz.MinSuffix

/-!
# Satz 117: Vorzeichen-Dichotomie für Fenster

Für ein Fenster der Länge `w` ab `x` mit `o` ungeraden und `e = w − o` geraden Schritten
entscheidet allein die Richtung `x → T^w x`, auf welcher Seite von `log₃ 2` der Anteil
`o / w` liegt:

* **fallend** (`1 ≤ T^w x ≤ x`): `3^o ≤ 2^w` (Satz 115a);
* **steigend** (`x ≤ T^w x`) und `x ≥ 2^e`: `2^w ≤ 2 · 3^o`.

Fallende Fenster haben also höchstens, steigende (ab genügend grossem Start) mindestens
etwa `(w − 1) · log₃ 2` ungerade Schritte. In einem Zyklus, dessen Glieder alle `≥ 2^E` sind,
gilt das für jedes Fenster zwischen zwei Gliedern. Beweis: Satz 113 (affine obere Schranke)
mit `x + 2^e ≤ 2x ≤ 2(x+1)`. Ehrlich: notwendige Bedingung, kein Ausschluss.
-/

namespace Collatz

/-- **Satz 117a.** Fallendes Fenster: `3^o ≤ 2^w`. -/
theorem falling_window {x w : Nat} (h1 : 1 ≤ Titer w x) (hfall : Titer w x ≤ x) :
    3 ^ oddsT w x ≤ 2 ^ w :=
  min_suffix h1 rfl hfall

/-- **Satz 117b.** Steigendes Fenster mit Start `x ≥ 2^e`: `2^w ≤ 2 · 3^o`. -/
theorem rising_window {x w : Nat} (hrise : x ≤ Titer w x)
    (hx : 2 ^ (w - oddsT w x) ≤ x) :
    2 ^ w ≤ 2 * 3 ^ oddsT w x := by
  have h := affine_upper w x
  have h1 : 2 ^ w * (x + 1) ≤ 2 ^ w * (Titer w x + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hrise 1)
  have h2 : 3 ^ oddsT w x * (x + 2 ^ (w - oddsT w x)) ≤ 3 ^ oddsT w x * (2 * (x + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 ^ w * (x + 1) ≤ (2 * 3 ^ oddsT w x) * (x + 1) := by
    have := Nat.le_trans h1 (Nat.le_trans h h2)
    rw [Nat.mul_left_comm, ← Nat.mul_assoc] at this
    exact this
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

end Collatz
