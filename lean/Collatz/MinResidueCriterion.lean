import Collatz.CycleMinMod128

/-!
# Satz 132: Ein allgemeines Restklassen-Kriterium für Bahnminima

Die Sätze 128 bis 131 sind Einzelfälle eines einzigen, schrankenfreien Kriteriums.
Sei `r` ein Rest modulo `2^k` mit `o = oddsT k r` ungeraden Schritten unter den ersten `k`.
Gilt
* `3^o < 2^k` (der Koeffizient fällt) und
* `T^k(r) < r` (der Rest selbst fällt),

so ist **keine** Zahl `m ≡ r (mod 2^k)` ein Bahnminimum. Beweis: Für `m = r + 2^k·a` gilt nach
der affinen Formel (Terras) `T^k(m) = T^k(r) + 3^o·a < r + 2^k·a = m`.

Damit wird jede Restklassen-Ausschliessung zu einer endlichen Prüfung an einem einzigen
Vertreter `r`, gültig für alle unendlich vielen `m` der Klasse. Ehrlich: Das Kriterium sagt
nichts über Klassen, deren Vertreter `r` selbst nicht fällt (etwa `r = 27` modulo 128).
-/

namespace Collatz

theorem min_residue_criterion {m k r : Nat} (hr : m % 2 ^ k = r)
    (h3 : 3 ^ oddsT k r < 2 ^ k) (hdrop : Titer k r < r)
    (hmin : ∀ j, m ≤ Titer j m) : False := by
  have hm : m = r + 2 ^ k * (m / 2 ^ k) := by rw [← hr]; exact (Nat.mod_add_div m (2 ^ k)).symm
  have hk := hmin k
  rw [hm, (affine k r (m / 2 ^ k)).1] at hk
  generalize m / 2 ^ k = a at hk
  have : 3 ^ oddsT k r * a ≤ 2 ^ k * a := Nat.mul_le_mul_right a (Nat.le_of_lt h3)
  omega

/-- Beispiel: Satz 131 für die Klasse 59 als Korollar (endliche Prüfung am Vertreter 59). -/
theorem min_not_59_mod_128 {m : Nat} (hmin : ∀ j, m ≤ Titer j m) : m % 128 ≠ 59 := by
  intro h
  exact min_residue_criterion (k := 7) (r := 59) h (by decide) (by decide) hmin

end Collatz
