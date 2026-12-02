import Collatz.SmallestRepresentative

/-!
# Satz 136: Schärfe des Prinzips des kleinsten Vertreters

Satz 135 zeigt: Ist `3^O < 2^k` und `3^O − 2^O < (2^k − 3^O)·2^O`, so fällt jedes `n ≥ 2^k`
mit `O` ungeraden unter `k` Schritten. Hier die Gegenrichtung, ebenfalls für alle Exponenten:
Mit `k = E + O` und dem expliziten Startwert

  `n = 2^E · (2^(O+1) − 1)`   (zuerst `E` gerade, dann `O` ungerade Schritte)

gilt `n ≥ 2^k`, `oddsT k n = O` und `T^k(n) = 2·3^O − 1`. Ist also `3^O < 2^k`, aber
`2·(2^k − 3^O) < 2^E`, so **fällt `n` nicht**, obwohl das Fenster kontrahiert: Das Prinzip
des kleinsten Vertreters bricht.

Zusammen mit Satz 135 heisst das: Das Prinzip gilt, wenn `2^k − 3^O` grösser als etwa
`(3/2)^O` ist, und es bricht, wenn `2^k − 3^O` kleiner als etwa `(3/2)^O / 2` ist. Bis auf
einen Faktor 2 ist es also **äquivalent zu einer diophantischen Ungleichung** über den Abstand
von `2^k` und `3^O`. Nach Baker (lineare Formen in Logarithmen) ist `2^k − 3^O` sogar
`≥ 3^O / O^C`, also viel grösser als `(3/2)^O`, so dass das Prinzip für alle grossen `O` gilt.
Baker ist hier nicht formalisiert; der Satz zeigt nur genau, wo er eingreifen würde.
Für alle `O < 300` tritt die Bruchbedingung nie ein (Rechnung, kein Beweis).
-/

namespace Collatz

private theorem srs_oddsT_add : ∀ a b n, oddsT (a + b) n = oddsT a n + oddsT b (Titer a n) := by
  intro a
  induction a with
  | zero => intro b n; simp [oddsT, Titer]
  | succ a ih =>
    intro b n
    rw [Nat.add_right_comm]
    show (if n % 2 = 1 then 1 else 0) + oddsT (a + b) (T n)
      = (if n % 2 = 1 then 1 else 0) + oddsT a (T n) + oddsT b (Titer a (T n))
    rw [ih]; omega

private theorem srs_Titer_add : ∀ a b n, Titer (a + b) n = Titer b (Titer a n) := by
  intro a
  induction a with
  | zero => intro b n; simp [Titer]
  | succ a ih =>
    intro b n
    rw [Nat.add_right_comm]
    show Titer (a + b) (T n) = Titer b (Titer a (T n))
    rw [ih]

private theorem srs_T_even (m n : Nat) : T (2 ^ (m + 1) * n) = 2 ^ m * n := by
  unfold T
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc, if_pos (by omega)]
  omega

private theorem srs_even : ∀ m n, Titer m (2 ^ m * n) = n ∧ oddsT m (2 ^ m * n) = 0 := by
  intro m
  induction m with
  | zero => intro n; simp [Titer, oddsT]
  | succ m ih =>
    intro n
    have hpar : 2 ^ (m + 1) * n % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]; omega
    constructor
    · show Titer m (T (2 ^ (m + 1) * n)) = n
      rw [srs_T_even]; exact (ih n).1
    · show (if 2 ^ (m + 1) * n % 2 = 1 then 1 else 0) + oddsT m (T (2 ^ (m + 1) * n)) = 0
      rw [srs_T_even, (ih n).2, if_neg (by omega)]

private theorem srs_odd : ∀ j a, 0 < a →
    Titer j (2 ^ j * a - 1) = 3 ^ j * a - 1 ∧ oddsT j (2 ^ j * a - 1) = j := by
  intro j
  induction j with
  | zero => intro a _; simp [Titer, oddsT]
  | succ j ih =>
    intro a ha
    have hp : 0 < 2 ^ j * a := Nat.mul_pos (Nat.two_pow_pos j) ha
    have e1 : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    have e2 : 2 ^ j * (3 * a) = 3 * (2 ^ j * a) := Nat.mul_left_comm _ _ _
    have hT : T (2 ^ (j + 1) * a - 1) = 2 ^ j * (3 * a) - 1 := by
      rw [e1, e2]
      generalize 2 ^ j * a = P at hp ⊢
      unfold T; rw [if_neg (by omega)]; omega
    have hodd : (2 ^ (j + 1) * a - 1) % 2 = 1 := by rw [e1]; omega
    have ih' := ih (3 * a) (by omega)
    constructor
    · show Titer j (T (2 ^ (j + 1) * a - 1)) = 3 ^ (j + 1) * a - 1
      rw [hT, ih'.1, Nat.pow_succ, Nat.mul_assoc]
    · show (if (2 ^ (j + 1) * a - 1) % 2 = 1 then 1 else 0) + oddsT j (T (2 ^ (j + 1) * a - 1))
        = j + 1
      rw [hT, ih'.2, if_pos hodd]; omega

/-- Der explizite Zeuge: `E` gerade, dann `O` ungerade Schritte. -/
theorem sharp_witness (E O : Nat) :
    2 ^ (E + O) ≤ 2 ^ E * (2 ^ (O + 1) - 1) ∧
    oddsT (E + O) (2 ^ E * (2 ^ (O + 1) - 1)) = O ∧
    Titer (E + O) (2 ^ E * (2 ^ (O + 1) - 1)) = 3 ^ O * 2 - 1 := by
  have hO : 2 ^ (O + 1) = 2 ^ O * 2 := Nat.pow_succ 2 O
  have hpos : 1 ≤ 2 ^ O := Nat.one_le_two_pow
  have hodd := srs_odd O 2 (by decide)
  have hev := srs_even E (2 ^ (O + 1) - 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.pow_add]
    apply Nat.mul_le_mul_left
    omega
  · rw [srs_oddsT_add, hev.2, hev.1, hO, hodd.2]; omega
  · rw [srs_Titer_add, hev.1, hO, hodd.1]

/-- Schärfe von Satz 135: Ist `2·(2^k − 3^O) < 2^E` (mit `k = E + O`), so gibt es ein
`n ≥ 2^k` mit `O` ungeraden Schritten, das nach `k` Schritten nicht fällt. -/
theorem smallest_rep_sharp {E O : Nat} (hgap : 2 * (2 ^ (E + O) - 3 ^ O) < 2 ^ E) :
    ∃ n, 2 ^ (E + O) ≤ n ∧ oddsT (E + O) n = O ∧ n ≤ Titer (E + O) n := by
  obtain ⟨h1, h2, h3⟩ := sharp_witness E O
  refine ⟨_, h1, h2, ?_⟩
  rw [h3]
  have hO : 2 ^ (O + 1) = 2 ^ O * 2 := Nat.pow_succ 2 O
  have hpos : 1 ≤ 2 ^ O := Nat.one_le_two_pow
  have hE : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  rw [hO, Nat.mul_sub, Nat.mul_one]
  have hk : 2 ^ (E + O) = 2 ^ E * 2 ^ O := Nat.pow_add 2 E O
  rw [hk] at hgap
  have : 2 ^ E * (2 ^ O * 2) = 2 * (2 ^ E * 2 ^ O) := by
    rw [Nat.mul_comm (2 ^ O) 2, Nat.mul_left_comm]
  rw [this]
  generalize 2 ^ E * 2 ^ O = K at *
  omega

end Collatz
