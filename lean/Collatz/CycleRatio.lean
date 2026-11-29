import Collatz.CycleSandwich
import Collatz.CycleUpper

/-!
# Satz 99: Spreizung eines T-Zyklus ist höchstens `2^E`

Sei `T^p(n) = n` ein Zyklus mit `O ≥ 1` ungeraden und `E = p − O` geraden Schritten.
Für je zwei Elemente `a, b` des Zyklus gilt

  `2^O · a ≤ 2^p · b`,   also   `max / min ≤ 2^{p−O} = 2^E`.

Beweis: Jedes Element ist Startpunkt desselben Zyklus mit derselben Anzahl `O` ungerader
Schritte (Rotationsinvarianz). Die obere Klammer (Satz 94) für `a` und die untere (Satz 93)
für `b` ergeben mit `D = 2^p − 3^O > 0`:
`D·2^O·a ≤ 2^p·(3^O − 2^O) ≤ D·2^p·b`. Kürzen von `D` liefert die Behauptung.

Mit Satz 72 (`max ≥ 2·min` für nichttriviale Zyklen) folgt insbesondere `E ≥ 2`.
-/

namespace Collatz

private theorem titer_succ' : ∀ k n, Titer (k + 1) n = T (Titer k n) := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih => intro n; show Titer (k + 1) (T n) = T (Titer (k + 1) n); rw [ih]; rfl

private theorem oddsT_add' : ∀ a b n, oddsT (a + b) n = oddsT a n + oddsT b (Titer a n) := by
  intro a
  induction a with
  | zero => intro b n; simp [oddsT, Titer]
  | succ a ih =>
    intro b n
    rw [Nat.add_right_comm]
    show (if n % 2 = 1 then 1 else 0) + oddsT (a + b) (T n)
      = (if n % 2 = 1 then 1 else 0) + oddsT a (T n) + oddsT b (Titer a (T n))
    rw [ih]; omega

private theorem rot_step {m p : Nat} (h1 : Titer p m = m) :
    Titer p (T m) = T m ∧ oddsT p (T m) = oddsT p m := by
  refine ⟨?_, ?_⟩
  · have : Titer (p + 1) m = Titer p (T m) := rfl
    rw [← this, titer_succ', h1]
  · have e1 := oddsT_add' 1 p m
    have e2 := oddsT_add' p 1 m
    rw [Nat.add_comm 1 p] at e1
    rw [h1, e1] at e2
    have e3 : Titer 1 m = T m := rfl
    rw [e3] at e2
    omega

/-- Rotationsinvarianz: jedes Zyklus-Element hat dieselbe Anzahl ungerader Schritte. -/
theorem cycle_rot {n p : Nat} (hc : Titer p n = n) : ∀ j,
    Titer p (Titer j n) = Titer j n ∧ oddsT p (Titer j n) = oddsT p n := by
  intro j
  induction j with
  | zero => exact ⟨hc, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [titer_succ']
    obtain ⟨g1, g2⟩ := rot_step h1
    exact ⟨g1, g2.trans h2⟩

/-- Kern der Rechnung, rein arithmetisch. -/
theorem ratio_core (X Y P a b : Nat) (hXY : Y < X)
    (hA : P * a * Y + P * Y ≤ P * X + X * a * Y)
    (hB : X * (b + 1) ≤ P * b + Y) : Y * a ≤ P * b := by
  have hXP : X < P := by
    rcases Nat.lt_or_ge X P with h | h
    · exact h
    · have : P * b ≤ X * b := Nat.mul_le_mul_right b h
      rw [Nat.mul_add, Nat.mul_one] at hB
      omega
  obtain ⟨D, rfl⟩ : ∃ D, P = X + D := ⟨P - X, by omega⟩
  simp only [Nat.add_mul] at hA
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul] at hB
  have hB' : X ≤ D * b + Y := by omega
  have hXX : X * X ≤ X * (D * b) + X * Y := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left X hB'
  have e1 : D * (a * Y + Y) = D * a * Y + D * Y := by
    rw [Nat.mul_add, Nat.mul_assoc]
  have e2 : D * (X * b + X) = X * (D * b) + D * X := by
    rw [Nat.mul_add, Nat.mul_left_comm D X b]
  have hD : D * (a * Y + Y) ≤ D * (X * b + X) := by
    rw [e1, e2]; omega
  have hD0 : 0 < D := by omega
  have h4 : a * Y + Y ≤ X * b + X := Nat.le_of_mul_le_mul_left hD hD0
  rw [Nat.add_mul, Nat.mul_comm Y a]
  omega

/-- **Satz 99.** Für je zwei Elemente `a = T^i(n)`, `b = T^j(n)` eines Zyklus mit `O ≥ 1`
gilt `2^O · a ≤ 2^p · b`. -/
theorem cycle_ratio {n p : Nat} (hc : Titer p n = n) (hO : 1 ≤ oddsT p n) (i j : Nat) :
    2 ^ oddsT p n * Titer i n ≤ 2 ^ p * Titer j n := by
  obtain ⟨hca, hoa⟩ := cycle_rot hc i
  obtain ⟨hcb, hob⟩ := cycle_rot hc j
  have hA := cycle_upper_sandwich hca
  have hB := cycle_lower_sandwich hcb
  rw [hoa] at hA
  rw [hob] at hB
  have hXY : 2 ^ oddsT p n < 3 ^ oddsT p n :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  exact ratio_core _ _ _ _ _ hXY hA hB

end Collatz
