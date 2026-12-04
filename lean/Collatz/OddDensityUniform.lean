import Collatz.OrbitDensity
import Collatz.CycleTransfer

/-!
# Satz 159: Gleichmässige Dichte der ungeraden Schritte, für jede Länge

Fällt eine Bahn nie unter ihr Startglied `m`, so gilt für jedes `k` (Satz über `orbitMin_density`)
`2^k · m^o ≤ (3m+1)^o`, wobei `o` die Zahl der ungeraden Schritte unter den ersten `k` ist.
Bisher wurde daraus nur für einzelne `k` (1000, 10 000) eine Zahl abgelesen. Hier wird die
Ungleichung in eine **lineare Schranke für alle `k` zugleich** verwandelt: Ist
`(3M+1)^b ≤ 2^a M^b` für eine Schranke `M ≤ m`, so folgt `b · k ≤ a · o` für jedes `k`.

Mit `a/b = 485/306 = 1.584967…`, knapp über `log₂ 3 = 1.584962…`, und `M = 2^20` (ohne
Auswahlaxiom, über Satz 151) heisst das: In **jedem** Anfangsstück
einer nie absteigenden Bahn ab `2^20` sind mindestens `306/485 = 63.09 %` der Schritte ungerade.
Ein Gegenbeispiel muss also nicht nur im Mittel, sondern in jedem Anfangsstück fast genau den
kritischen Anteil `1/log₂ 3` an ungeraden Schritten halten.
-/

namespace Collatz

/-- Lineare Form der Dichteschranke: aus `2^k M^o ≤ (3M+1)^o` und `(3M+1)^b ≤ 2^a M^b`
folgt `b·k ≤ a·o`. -/
theorem density_linear {M k o a b : Nat} (hM : 1 ≤ M)
    (h : 2 ^ k * M ^ o ≤ (3 * M + 1) ^ o) (hc : (3 * M + 1) ^ b ≤ 2 ^ a * M ^ b) :
    b * k ≤ a * o := by
  have h1 : (2 ^ k * M ^ o) ^ b ≤ ((3 * M + 1) ^ o) ^ b := Nat.pow_le_pow_left h b
  have h2 : ((3 * M + 1) ^ b) ^ o ≤ (2 ^ a * M ^ b) ^ o := Nat.pow_le_pow_left hc o
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h2
  rw [Nat.mul_comm o b] at h1
  rw [Nat.mul_comm b o] at h2
  have h3 : 2 ^ (k * b) * M ^ (b * o) ≤ 2 ^ (a * o) * M ^ (b * o) := by
    rw [Nat.mul_comm b o] at h1 ⊢
    exact Nat.le_trans h1 h2
  have hMp : 0 < M ^ (b * o) := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have h4 := Nat.le_of_mul_le_mul_right h3 hMp
  rw [Nat.mul_comm b k]
  rcases Nat.lt_or_ge (a * o) (k * b) with hl | hg
  · exfalso
    have h5 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a * o + 1 ≤ k * b from hl)
    rw [Nat.pow_succ] at h5
    have h6 := Nat.two_pow_pos (a * o)
    omega
  · exact hg

theorem dens_c20 : (3 * 1048576 + 1) ^ 306 ≤ 2 ^ 485 * 1048576 ^ 306 := by decide +kernel

/-- **Satz 159 (ohne Auswahlaxiom).** Fällt `m ≥ 2` nie unter sich selbst, so sind in jedem
Anfangsstück der Länge `k` mindestens `306/485` der Schritte ungerade: `306 k ≤ 485 o`. -/
theorem orbitMin_density_linear {m : Nat} (h2 : 2 ≤ m) (hmin : IsOrbitMin m) (k : Nat) :
    306 * k ≤ 485 * oddsT k m := by
  have hB : 1048576 ≤ m :=
    cycle_min_ge_of_descent descent_below_pow20 h2 (fun j => orbitMin_Titer hmin j)
  exact density_linear (by decide)
    (density_mono (by decide) hB (orbitMin_density (by omega) hmin k)) dens_c20

end Collatz
