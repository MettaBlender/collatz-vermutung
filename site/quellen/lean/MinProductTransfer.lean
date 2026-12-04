import Collatz.MinProductBound

/-!
# Satz 158: Übertragungsprinzip II, Abstieg plus Produktschranke

Satz 157 als allgemeines Prinzip für jede Abstiegsschranke `B`: Fällt jede Zahl `2 ≤ n < B`
irgendwann echt unter sich, und gibt es für jedes `O < N` einen Exponenten `q` mit
  `2^q ≤ 2 · 3^O`  und  `(3B+1)^O < 2^q · B^O`,
dann ist jeder Zyklus mit weniger als `N` ungeraden Schritten trivial.

Die Zahlbedingung verlangt, dass zwischen `3^O` und `3^O (1 + 1/(3B))^O` keine Zweierpotenz liegt.
Sie gilt, solange `O` klein gegen `B` ist, ausser dort, wo `q/O` den Wert `log₂ 3` sehr gut
annähert. Eine Verbesserung der Abstiegsschranke überträgt sich damit sofort auf Zyklen:
`B = 2^20` gibt `N = 2966` (Satz 157), `B = 2^30` gäbe `N = 47468`, `B = 2^40` über zehn Millionen.
Die Arbeit verschiebt sich also vollständig auf die Abstiegsaussage für endlich viele Zahlen.
-/

namespace Collatz

private theorem pt_triv : ∀ j n, (n = 1 ∨ n = 2) → (Titer j n = 1 ∨ Titer j n = 2) := by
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

/-- **Satz 158 (Übertragungsprinzip II).** -/
theorem cycle_trivial_of_descent_product {B N x p : Nat} (hB : 0 < B)
    (hdesc : ∀ n, 2 ≤ n → n < B → ∃ j, Titer j n < n) (hchk : mpGo B N 0 0 = true)
    (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x) (hO : oddsT p x < N) : x = 1 ∨ x = 2 := by
  obtain ⟨i, hi, hmin, hodd, -⟩ := cycle_min_odd hp hx hc
  obtain ⟨hcm, hom⟩ := cycle_rot hc i
  have hm0 : 0 < Titer i x := by omega
  have hminm : ∀ j, Titer i x ≤ Titer j (Titer i x) := by
    intro j; rw [← Titer_add]; exact hmin (i + j)
  have hm1 : Titer i x = 1 := by
    rcases Nat.lt_or_ge (Titer i x) 2 with h | h
    · omega
    · exfalso
      have hBm := cycle_min_ge_of_descent hdesc h hminm
      have hlt := cycle_three_pow_lt hp hm0 hcm
      have hprod := product_bound_mono hB hBm (cycle_product_bound_ge hm0 hcm hminm)
      rw [hom] at hlt hprod
      obtain ⟨q, hq⟩ := mpGo_sound N 0 0 hchk (oddsT p x) (Nat.zero_le _) (by omega)
      have hq' : Nat.ble (2 ^ q) (2 * 3 ^ oddsT p x) = true ∧
          Nat.blt ((3 * B + 1) ^ oddsT p x) (2 ^ q * B ^ oddsT p x) = true := by
        simpa only [mpOk, Bool.and_eq_true] using hq
      have h1 := Nat.le_of_ble_eq_true hq'.1
      have h2 : (3 * B + 1) ^ oddsT p x + 1 ≤ 2 ^ q * B ^ oddsT p x :=
        Nat.le_of_ble_eq_true hq'.2
      have hqp : q ≤ p := by
        rcases Nat.lt_or_ge p q with hl | hg
        · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p + 1 ≤ q by omega)
          rw [Nat.pow_succ] at this
          omega
        · exact hg
      have h3 : 2 ^ q * B ^ oddsT p x ≤ 2 ^ p * B ^ oddsT p x :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hqp)
      omega
  have hx' : Titer (p - i) (Titer i x) = x := by
    rw [← Titer_add, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi), hc]
  rw [hm1] at hx'
  rw [← hx']
  exact pt_triv _ 1 (Or.inl rfl)

/-- Satz 157 als Spezialfall von Satz 158 mit `B = 2^20`, `N = 2966`. -/
theorem cycle_odds_lt2966_trivial' {x p : Nat} (hp : 0 < p) (hx : 0 < x) (hc : Titer p x = x)
    (hO : oddsT p x < 2966) : x = 1 ∨ x = 2 :=
  cycle_trivial_of_descent_product (by decide) descent_below_pow20 mpGo2966 hp hx hc hO

end Collatz
