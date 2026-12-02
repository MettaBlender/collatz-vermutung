import Collatz.PowerGap

/-!
# Satz 139: Dichotomie der Anfangsfenster am Bahnminimum

Sei `m` ein Bahnminimum (`m ≤ T^j(m)` für alle `j`, z. B. das kleinste Glied eines Zyklus)
und `k` eine Fensterlänge mit `2^k ≤ m`, `o = oddsT k m`. Dann gilt **eines** von beiden:

* das Fenster expandiert: `2^k ≤ 3^o`, oder
* es kontrahiert nur „knapp“: `3^o < 2^k` und `(2^k − 3^o + 1) · 2^o ≤ 3^o`,
  d. h. `2^k − 3^o < (3/2)^o`.

Sonst würde `m` nach Satz 135 nach `k` Schritten unter sich fallen. Mit der elementaren
Lücke aus Satz 138 folgt: Für `3 ≤ k`, `2^k ≤ m` und höchstens vier ungerade Schritte muss das
Fenster expandieren.

Ehrlich: In diesem Bereich ist das inhaltlich gleichwertig zu Satz 113 (affine Schranke am
Minimum); neu ist die Form als Dichotomie, die zeigt, dass ein grosses Zyklusminimum für
jedes kontrahierende Anfangsfenster eine extreme Annäherung `3^o ≈ 2^k` erzwingt. Genau das
schliesst Baker für grosse `o` aus; ohne Baker bleibt es offen. Kein Zyklenausschluss.
-/

namespace Collatz

theorem min_prefix_dichotomy {m k : Nat} (hmin : ∀ j, m ≤ Titer j m) (hk : 2 ^ k ≤ m) :
    2 ^ k ≤ 3 ^ oddsT k m ∨
    (3 ^ oddsT k m < 2 ^ k ∧ (2 ^ k - 3 ^ oddsT k m + 1) * 2 ^ oddsT k m ≤ 3 ^ oddsT k m) := by
  by_cases he : 2 ^ k ≤ 3 ^ oddsT k m
  · exact Or.inl he
  · refine Or.inr ⟨by omega, ?_⟩
    apply Nat.le_of_not_lt
    intro hD
    have := smallest_rep_descent (by omega) hD hk
    have := hmin k
    omega

theorem min_prefix_small_odds {m k : Nat} (hmin : ∀ j, m ≤ Titer j m) (hk3 : 3 ≤ k)
    (hk : 2 ^ k ≤ m) (ho : oddsT k m ≤ 4) : 2 ^ k ≤ 3 ^ oddsT k m := by
  apply Nat.le_of_not_lt
  intro h3
  have := smallest_rep_small_odds hk3 h3 ho hk
  have := hmin k
  omega

end Collatz
