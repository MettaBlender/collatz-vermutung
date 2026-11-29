import Collatz.OrbitFlow

/-!
# Satz 107: Die 2-adische Barriere für Restklassen-Argumente

Die Sätze 102 bis 106 zählen Zyklusglieder nach Restklassen mod `2^k`. Hier steht, warum
solche Argumente allein nie einen Zyklus ausschliessen können.

Die 2-adische Zahl `-1 = …1111₂` ist ein Fixpunkt von `T`, denn `(3·(-1)+1)/2 = -1`. In
natürlichen Zahlen sieht man das auf jeder Stufe: Ist `x ≡ -1 (mod 2^(k+1))`, so ist `x`
ungerade und `T(x) ≡ -1 (mod 2^k)`. Die Restklasse von `-1` bildet also auf jeder Stufe
einen konsistenten "Pseudo-Zyklus" der Länge 1, der jede Fluss- und Bilanzgleichung
lokal erfüllt.

Ausgeschlossen wird dieser Pseudo-Zyklus erst durch eine archimedische Grössenbedingung:
Er besteht nur aus ungeraden Schritten, und ein echter Zyklus braucht `2^p > 3^O`
(Satz 98ff.). Ein Beweis der Zyklus-Freiheit muss also 2-adische Information mit
Grösseninformation (Logarithmen, Baker-Theorie oder Ähnliches) verbinden. Restklassen
allein reichen nicht.
-/

namespace Collatz

/-- **Satz 107.** Die Restklasse von `-1` ist auf jeder 2-adischen Stufe `T`-stabil:
aus `x ≡ -1 (mod 2^(k+1))` folgt `x` ungerade und `T x ≡ -1 (mod 2^k)`. -/
theorem neg_one_class (k x : Nat) (hx : x % 2 ^ (k + 1) = 2 ^ (k + 1) - 1) :
    x % 2 = 1 ∧ T x % 2 ^ k = 2 ^ k - 1 := by
  have hM : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [hM] at hx
  generalize 2 ^ k = M at hx hpos ⊢
  have hpar : x % (2 * M) % 2 = x % 2 := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right 2 M)
  have hodd : x % 2 = 1 := by omega
  refine ⟨hodd, ?_⟩
  have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
  have e2 : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
  have hm : (3 * x + 1) % (2 * M) = 2 * ((3 * x + 1) / 2 % M) := by
    conv => lhs; rw [e2]
    exact Nat.mul_mod_mul_left 2 _ M
  have hq := Nat.mod_add_div x (2 * M)
  have e : 3 * x + 1 = (2 * M - 2) + 2 * M * (3 * (x / (2 * M)) + 2) := by
    have : 2 * M * (3 * (x / (2 * M)) + 2) = 3 * (2 * M * (x / (2 * M))) + 4 * M := by
      rw [Nat.mul_add, Nat.mul_left_comm]; omega
    generalize 2 * M * (3 * (x / (2 * M)) + 2) = R at this ⊢
    generalize 2 * M * (x / (2 * M)) = P at hq this
    generalize x % (2 * M) = a at hq hx
    omega
  have h2 : (3 * x + 1) % (2 * M) = 2 * M - 2 := by
    rw [e, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  rw [hT]
  omega

end Collatz
