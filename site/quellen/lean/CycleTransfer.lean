import Collatz.CycleMinBound

/-!
# Satz 152: Übertragungsprinzip — Abstieg unter `B` schliesst Zyklen aus

Satz 151 als allgemeines Prinzip, für jede Schranke `B` und jede Anzahl `O` ungerader Schritte:
Fällt jede Zahl `2 ≤ n < B` irgendwann echt unter sich, und gilt für die kleinste Zweierpotenz
`2^q > 3^O` die Zahlbedingung
  `3^O ≤ B · 2^O` und `B · 2^O · 3^O < 2^q · (B · 2^O + 2^O − 3^O)`,
dann ist jeder Zyklus mit genau `O` ungeraden Schritten trivial, gleich welcher Länge `p`.

Die Bedingung hängt nur davon ab, wie nahe `2^q` an `3^O` liegt: Mit `2^q = 3^O(1 + ε)` lautet
sie ungefähr `B > (3/2)^O / ε`. Grosse `B` braucht man also genau dort, wo `q/O` den Wert
`log₂ 3` von oben besonders gut annähert (Rekorde bei `O = 5, 17, 29, 41, 94, 147, 200, 253, 306, …`). So wird die
Zyklenfrage für festes `O` vollständig auf eine Abstiegsaussage für endlich viele Zahlen
zurückgeführt, und umgekehrt zeigt das Prinzip, welche `O` eine gegebene Abstiegsschranke abdeckt.
-/

namespace Collatz

/-- Ein Zyklenminimum `m ≥ 2` liegt nicht unter `B`, wenn alles unter `B` absteigt. -/
theorem cycle_min_ge_of_descent {B m : Nat}
    (hdesc : ∀ n, 2 ≤ n → n < B → ∃ j, Titer j n < n)
    (hm : 2 ≤ m) (hmin : ∀ j, m ≤ Titer j m) : B ≤ m := by
  rcases Nat.lt_or_ge m B with h | h
  · obtain ⟨j, hj⟩ := hdesc m hm h
    exact absurd (hmin j) (Nat.not_le_of_lt hj)
  · exact h

private theorem tr_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
  intro j
  induction j with
  | zero => intro n h; exact h
  | succ j ih =>
    intro n h
    show Titer j (T n) = 1 ∨ Titer j (T n) = 2
    apply ih
    rcases h with rfl | rfl
    · right; rfl
    · left; rfl

/-- **Satz 152 (Übertragungsprinzip).** -/
theorem cycle_trivial_of_descent {B O q x p : Nat}
    (hdesc : ∀ n, 2 ≤ n → n < B → ∃ j, Titer j n < n)
    (hq : 2 ^ (q - 1) ≤ 3 ^ O) (hA : 3 ^ O ≤ B * 2 ^ O)
    (hk : B * 2 ^ O * 3 ^ O < 2 ^ q * (B * 2 ^ O + 2 ^ O - 3 ^ O))
    (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x) (hO : oddsT p x = O) :
    x = 1 ∨ x = 2 := by
  obtain ⟨i, hi, hmin, hodd, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, hom⟩ := cycle_rot hc i
  have hm0 : 0 < Titer i x := by omega
  have hOm : oddsT p (Titer i x) = O := by rw [hom]; exact hO
  have hminm : ∀ j, Titer i x ≤ Titer j (Titer i x) := by
    intro j; rw [← Titer_add]; exact hmin (i + j)
  have hm1 : Titer i x = 1 := by
    rcases Nat.lt_or_ge (Titer i x) 2 with h | h
    · omega
    · exfalso
      have hlt := cycle_three_pow_lt hp hm0 hcm
      have heq := cycle_equation hcm
      have hU := cT_upper p (Titer i x)
      rw [hOm] at hlt heq hU
      have hP : 2 ^ q ≤ 2 ^ p := by
        apply Nat.pow_le_pow_right (by decide)
        rcases Nat.lt_or_ge p q with hl | hg
        · exfalso
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p ≤ q - 1 by omega)
          omega
        · exact hg
      exact mb_core hlt hP heq hU (cycle_min_ge_of_descent hdesc h hminm) hA hk
  have hx' : Titer (p - i) (Titer i x) = x := by
    rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
  rw [hm1] at hx'
  rw [← hx']
  exact tr_triv _ 1 (Or.inl rfl)

/-- Die Abstiegsaussage unter `2^20` aus Satz 151, in der Form des Übertragungsprinzips. -/
theorem descent_below_pow20 : ∀ n, 2 ≤ n → n < 1048576 → ∃ j, Titer j n < n := by
  intro n h2 hn
  have := dscChk_sound 1048576 dkAll n hn (by omega)
  rw [Nat.zero_add] at this
  exact this

end Collatz
