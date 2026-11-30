import Collatz.CycleSpread
import Collatz.CycleExtremes

/-!
# Satz 111: Plus-Eins-Wachstum und obere Spreizung von Zyklen

Für jede natürliche Zahl `x` und jede Schrittzahl `w` mit `o = oddsT w x` ungeraden Schritten:

  `2^o · (T^w x + 1) ≤ 3^o · (x + 1)`.

Der Wert `x + 1` wächst also höchstens um den Faktor `3/2` pro ungeradem Schritt und
fällt (oder bleibt) bei jedem geraden Schritt. Beweis: ungerade `2(Tx+1) = 3(x+1)`,
gerade `Tx + 1 = x/2 + 1 ≤ x + 1`.

**Folgerung für Zyklen.** In jedem T-Zyklus der Länge `p ≥ 1` mit `O` ungeraden Schritten gilt
für den Startpunkt `n` und jedes Glied `T^j n`:

  `2^O · (T^j n + 1) ≤ 3^O · (n + 1)`.

Da `n` ein beliebiges Zyklusglied sein darf, insbesondere das Minimum `μ`, folgt
`Max + 1 ≤ (3/2)^O · (μ + 1)`. Das ist die *obere* Spreizungsschranke in den ungeraden
Schritten, komplementär zu Satz 99 (`Max ≤ 2^E · Min` in den geraden Schritten).
Ehrlich: eine Schranke, kein Ausschluss.
-/

namespace Collatz

/-- **Satz 111 (allgemein).** Plus-Eins-Wachstum für alle `x` und `w`. -/
theorem plus_one_growth : ∀ w x,
    2 ^ oddsT w x * (Titer w x + 1) ≤ 3 ^ oddsT w x * (x + 1) := by
  intro w
  induction w with
  | zero => intro x; show 1 * (x + 1) ≤ 1 * (x + 1); exact Nat.le_refl _
  | succ w ih =>
    intro x
    have hI := ih (T x)
    have e1 : oddsT (w + 1) x = (if x % 2 = 1 then 1 else 0) + oddsT w (T x) := rfl
    have e2 : Titer (w + 1) x = Titer w (T x) := rfl
    rw [e1, e2]
    generalize oddsT w (T x) = o at hI ⊢
    generalize Titer w (T x) = y at hI ⊢
    by_cases hx : x % 2 = 1
    · rw [if_pos hx, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_one]
      have hs := cs_odd_step x hx
      calc 2 * 2 ^ o * (y + 1) = 2 * (2 ^ o * (y + 1)) := by rw [Nat.mul_assoc]
        _ ≤ 2 * (3 ^ o * (T x + 1)) := Nat.mul_le_mul_left 2 hI
        _ = 3 ^ o * (2 * (T x + 1)) := by rw [Nat.mul_left_comm]
        _ = 3 ^ o * (3 * (x + 1)) := by rw [hs]
        _ = 3 * 3 ^ o * (x + 1) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    · rw [if_neg hx, Nat.zero_add]
      have hT : T x + 1 ≤ x + 1 := by
        have : T x = x / 2 := by unfold T; rw [if_pos (by omega)]
        rw [this]; omega
      exact Nat.le_trans hI (Nat.mul_le_mul_left _ hT)

private theorem oddsT_split : ∀ a b n, oddsT (a + b) n = oddsT a n + oddsT b (Titer a n) := by
  intro a
  induction a with
  | zero => intro b n; rw [Nat.zero_add]; show oddsT b n = 0 + oddsT b n; omega
  | succ a ih =>
    intro b n
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    show (if n % 2 = 1 then 1 else 0) + oddsT (a + b) (T n)
      = ((if n % 2 = 1 then 1 else 0) + oddsT a (T n)) + oddsT b (Titer a (T n))
    rw [ih]; omega

/-- **Satz 111 (Zyklus).** Jedes Glied `T^j n` eines Zyklus erfüllt
`2^O · (T^j n + 1) ≤ 3^O · (n + 1)`. -/
theorem cycle_plus_one_spread {n p : Nat} (hp : 0 < p) (hc : Titer p n = n) (j : Nat) :
    2 ^ oddsT p n * (Titer j n + 1) ≤ 3 ^ oddsT p n * (n + 1) := by
  rw [ce_period hc j]
  have hd : j % p ≤ p := Nat.le_of_lt (Nat.mod_lt j hp)
  have hg := plus_one_growth (j % p) n
  have hs := oddsT_split (j % p) (p - j % p) n
  rw [Nat.add_sub_cancel' hd] at hs
  generalize oddsT (j % p) n = o at hg hs
  generalize oddsT (p - j % p) (Titer (j % p) n) = r at hs
  rw [hs, Nat.pow_add, Nat.pow_add]
  have h23 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
  calc 2 ^ o * 2 ^ r * (Titer (j % p) n + 1)
      = 2 ^ r * (2 ^ o * (Titer (j % p) n + 1)) := by
        rw [Nat.mul_comm (2 ^ o), Nat.mul_assoc]
    _ ≤ 3 ^ r * (3 ^ o * (n + 1)) := Nat.mul_le_mul h23 hg
    _ = 3 ^ o * 3 ^ r * (n + 1) := by rw [Nat.mul_left_comm, Nat.mul_assoc]

end Collatz
