import Collatz.CycleRatio
import Collatz.CycleUnique

/-!
# Skalierte Zyklen: Jeder T-Zyklus ist ein Zyklus der `3n + D`-Abbildung auf den c-Werten

Für einen Zyklus der Länge `p` mit `O` ungeraden Schritten sei `D = 2^p − 3^O` (ungerade).
Die Zyklusgleichung (Terras.lean) sagt `D · x = c_p(x)`. Wir zeigen:

* Alle Glieder eines Zyklus haben dasselbe `O`, also dasselbe `D`. Darum ist die Ordnung
  der Glieder genau die Ordnung ihrer c-Werte: `x < y ↔ c_p(x) < c_p(y)`. Das Zyklenminimum
  ist das Glied mit dem kleinsten c-Wert, also die Drehung des Paritätsworts mit dem
  kleinsten c (Satz 145 sagt, welche Drehungen verschiedene Glieder geben).
* Mit `T_D(n) = n/2` (n gerade) bzw. `(3n + D)/2` (n ungerade) gilt `T_D(D · x) = D · T(x)`
  für jedes ungerade `D`. Der skalierte Zyklus `D·x_0, D·x_1, …` ist also ein Zyklus von
  `T_D`, und seine Glieder sind genau die c-Werte `c_p(x_j)` der Drehungen.

Damit wird die Zyklensuche für `3n + 1` zur Frage, wann die rein kombinatorisch
definierten c-Werte der Drehungen eines Worts einen `T_D`-Zyklus bilden (Lagarias' Sicht
der `3x + d`-Probleme).
-/

namespace Collatz

private theorem cs_succ : ∀ k n, Titer (k + 1) n = T (Titer k n) := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih => intro n; show Titer (k + 1) (T n) = T (Titer (k + 1) n); rw [ih]; rfl

/-- Die `3n + D`-Abbildung. -/
def TD (D n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + D) / 2

/-- Für ungerades `D` vertauscht die Skalierung mit `D` die Abbildungen: `T_D(D·x) = D·T(x)`. -/
theorem TD_scale {D : Nat} (hD : D % 2 = 1) (x : Nat) : TD D (D * x) = D * T x := by
  obtain ⟨d, rfl⟩ : ∃ d, D = 2 * d + 1 := ⟨D / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q := ⟨x / 2, by omega⟩
    have h1 : (2 * d + 1) * (2 * q) % 2 = 0 := by
      rw [Nat.mul_comm 2 q, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
    have h2 : 2 * q % 2 = 0 := Nat.mul_mod_right 2 q
    unfold TD T
    rw [if_pos h1, if_pos h2, Nat.mul_comm 2 q, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by decide), Nat.mul_div_cancel _ (by decide)]
  · obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q + 1 := ⟨x / 2, by omega⟩
    have h1 : ¬ (2 * d + 1) * (2 * q + 1) % 2 = 0 := by
      intro h
      have a1 : (2 * d + 1) % 2 = 1 := by omega
      have a2 : (2 * q + 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, a1, a2] at h
      exact absurd h (by decide)
    have h2 : ¬ (2 * q + 1) % 2 = 0 := by omega
    unfold TD T
    rw [if_neg h1, if_neg h2]
    have e1 : 3 * ((2 * d + 1) * (2 * q + 1)) + (2 * d + 1) = 2 * ((2 * d + 1) * (3 * q + 2)) := by
      rw [Nat.mul_comm 3, Nat.mul_assoc, ← Nat.mul_add_one, Nat.mul_left_comm]
      congr 1; omega
    have e2 : 3 * (2 * q + 1) + 1 = 2 * (3 * q + 2) := by omega
    rw [e1, e2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

/-- `2^p − 3^O` ist ungerade für `p ≥ 1` und `3^O < 2^p`. -/
theorem cycle_D_odd {p O : Nat} (hp : 0 < p) (h : 3 ^ O < 2 ^ p) : (2 ^ p - 3 ^ O) % 2 = 1 := by
  have h3 := three_pow_odd O
  have h2 : 2 ^ p % 2 = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.pow_succ]; exact Nat.mul_mod_left _ _
  omega

/-- **Satz 146 (a): Ordnung der Zyklenglieder = Ordnung der c-Werte.** Zwei Zyklus-Startpunkte
`x, y ≥ 1` der Länge `p` mit gleich vielen ungeraden Schritten (z. B. zwei Glieder desselben
Zyklus) erfüllen `x < y ↔ c_p(x) < c_p(y)`. -/
theorem cycle_order_by_cT {x y p : Nat} (hp : 0 < p) (hx : 0 < x)
    (hcx : Titer p x = x) (hcy : Titer p y = y) (ho : oddsT p y = oddsT p x) :
    x < y ↔ cT p x < cT p y := by
  have ex := cycle_equation hcx
  have ey := cycle_equation hcy
  rw [ho] at ey
  have hD : 0 < 2 ^ p - 3 ^ oddsT p x := by
    have := cycle_three_pow_lt hp hx hcx; omega
  rw [← ex, ← ey]
  constructor
  · intro h; exact Nat.mul_lt_mul_of_pos_right h hD
  · intro h
    apply Nat.lt_of_not_le
    intro hle
    have := Nat.mul_le_mul_right (2 ^ p - 3 ^ oddsT p x) hle
    omega

/-- Glieder desselben Zyklus: Ordnung über die c-Werte. -/
theorem cycle_members_order {x p i j : Nat} (hp : 0 < p) (hc : Titer p x = x)
    (hi : 0 < Titer i x) :
    Titer i x < Titer j x ↔ cT p (Titer i x) < cT p (Titer j x) := by
  obtain ⟨hci, hoi⟩ := cycle_rot hc i
  obtain ⟨hcj, hoj⟩ := cycle_rot hc j
  exact cycle_order_by_cT hp hi hci hcj (hoj.trans hoi.symm)

/-- **Satz 146 (b): Der skalierte Zyklus.** Für ein Glied `x ≥ 1` eines Zyklus der Länge
`p ≥ 1` mit `D = 2^p − 3^O` gilt für jedes `j`: `D · T^j(x) = c_p(T^j(x))`, und
`T_D` bildet `c_p(T^j(x))` auf `c_p(T^{j+1}(x))` ab. Die c-Werte der Drehungen bilden also
einen Zyklus der `3n + D`-Abbildung. -/
theorem cycle_scaled {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x) (j : Nat) :
    (2 ^ p - 3 ^ oddsT p x) * Titer j x = cT p (Titer j x) ∧
    TD (2 ^ p - 3 ^ oddsT p x) (cT p (Titer j x)) = cT p (Titer (j + 1) x) := by
  have hDodd := cycle_D_odd hp (cycle_three_pow_lt hp hx hc)
  have hval : ∀ i, (2 ^ p - 3 ^ oddsT p x) * Titer i x = cT p (Titer i x) := by
    intro i
    obtain ⟨hci, hoi⟩ := cycle_rot hc i
    have e := cycle_equation hci
    rw [hoi, Nat.mul_comm] at e
    exact e
  refine ⟨hval j, ?_⟩
  rw [← hval j, ← hval (j + 1), TD_scale hDodd]
  congr 1
  exact (cs_succ j x).symm

end Collatz
