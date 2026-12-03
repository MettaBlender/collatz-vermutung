import Collatz.PowerGap72023

/-!
# Satz 144: Kurze Zyklen liegen ganz unter `2^p`

Folgerung aus Satz 143: Ist `x` ein Glied eines Zyklus von `T` der Länge `1 ≤ p ≤ 44`
(also `T^p(x) = x`, `x ≥ 1`), so ist `x < 2^p`. Und zwar **jedes** Glied, nicht nur das
kleinste.

Beweis: Im Zyklus ist `3^o < 2^p` (`T_cycle_coeff`). Wäre `x ≥ 2^p`, so würde nach Satz 143
(Stoppzeit = Koeffizienten-Stoppzeit bis Länge 44) `T^p(x) < x` folgen, Widerspruch.

Vergleich: Satz 137 brauchte die stärkere Voraussetzung `2 · 3^o ≤ 2^p`. Hier genügt
`p ≤ 44`, beliebig nah an `3^o ≈ 2^p`.

Ehrlich zur Lückenleiter: Die nächste Stufe (`k ≥ 19`, Lücke 347141) lässt sich mit billigen
Moduln nicht erreichen. Grund ist die echte Fast-Lösung `2^18 = 3^11 + 84997`: Modulo
`2^19 · N` hat sie für jedes `N`, in dem `3` eine Ordnung teilt `2^16 · (ungerade)` hat,
eine Scheinlösung mit `k ≥ 19` (`O ≡ 11 + 2^16 mod 2^17`). Um sie auszuschliessen, braucht
man Primzahlen `p` mit `2^17 | ord_p(3)` und kleinem `ord_p(2)`; unter `p ≤ 2.6·10^10`
gibt es keine mit `ord_p(2) ≤ 4096`. Genau hier zeigt sich, warum man für alle `O` Baker braucht.
-/

namespace Collatz

/-- Jedes Glied eines Zyklus der Länge `1 ≤ p ≤ 44` ist kleiner als `2^p`. -/
theorem cycle_member_below_upto44 {x p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 44)
    (hc : Titer p x = x) (hx : 1 ≤ x) : x < 2 ^ p := by
  apply Nat.lt_of_not_le
  intro hge
  have h3 := T_cycle_coeff (by omega) hc hx
  have := descent_of_coeff_upto44 hp1 hp h3 hge
  omega

end Collatz
