import Collatz.CycleMoments
import Collatz.Korec

/-!
# Satz 113: Scharfe affine Schranke und Präfix-Bedingung am Bahnminimum

Für jedes `x` und jedes `w` mit `o = oddsT w x` ungeraden und `e = w − o` geraden Schritten:

  `2^w · (T^w x + 1) ≤ 3^o · (x + 2^e)`.

(Ungerade: `2(Tx) = 3x+1`; gerade: `2(Tx) = x`; Induktion durch Voranstellen eines Schritts.)

**Spiegel zu Satz 112.** Ist `μ ≥ 1` das Minimum seiner Vorwärtsbahn (`T^j μ ≥ μ` für alle `j`,
z. B. das kleinste Glied eines Zyklus), dann gilt für jedes Fenster

  `2^w · (μ + 1) ≤ 3^o · (μ + 2^e)`.

Für grosses `μ` (gegenüber `2^e`) heisst das `2^w ≲ 3^o`: Jedes Anfangsstück ab dem Minimum
hat *mindestens* etwa `w · log₃ 2 ≈ 0.63 w` ungerade Schritte, während ab dem Maximum
höchstens so viele erlaubt sind (Satz 112). Ehrlich: notwendige Bedingungen, kein Ausschluss.
-/

namespace Collatz

/-- **Satz 113 (allgemein).** Scharfe affine Schranke für alle `x`, `w`. -/
theorem affine_upper : ∀ w x,
    2 ^ w * (Titer w x + 1) ≤ 3 ^ oddsT w x * (x + 2 ^ (w - oddsT w x)) := by
  intro w
  induction w with
  | zero => intro x; show 1 * (x + 1) ≤ 1 * (x + 2 ^ 0); simp
  | succ w ih =>
    intro x
    have hI := ih (T x)
    have hle := oddsT_le w (T x)
    have h2T := two_mul_T x
    have e1 : oddsT (w + 1) x = (if x % 2 = 1 then 1 else 0) + oddsT w (T x) := rfl
    have e2 : Titer (w + 1) x = Titer w (T x) := rfl
    rw [e1, e2]
    generalize oddsT w (T x) = o at hI hle ⊢
    generalize Titer w (T x) = y at hI ⊢
    rw [Nat.pow_succ]
    by_cases hx : x % 2 = 1
    · rw [if_pos hx]
      rw [if_neg (show ¬ x % 2 = 0 by omega)] at h2T
      have ee : w + 1 - (1 + o) = w - o := by omega
      rw [ee, Nat.add_comm 1 o, Nat.pow_succ]
      generalize w - o = e at hI ⊢
      have hC : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      generalize 2 ^ e = C at hI hC ⊢
      generalize 2 ^ w = A at hI ⊢
      generalize 3 ^ o = B at hI ⊢
      have f1 : B * (T x + C) = B * T x + B * C := Nat.mul_add _ _ _
      have f3 : 2 * (B * T x) = 3 * (B * x) + B := by
        rw [Nat.mul_left_comm, h2T, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
      have f4 : B * 3 * (x + C) = 3 * (B * x) + 3 * (B * C) := by
        rw [Nat.mul_comm B 3, Nat.mul_assoc, Nat.mul_add, Nat.mul_add]
      have f5 : B ≤ B * C := by
        have := Nat.mul_le_mul_left B hC; rwa [Nat.mul_one] at this
      have f6 : A * 2 * (y + 1) = 2 * (A * (y + 1)) := by
        rw [Nat.mul_comm A 2, Nat.mul_assoc]
      rw [f6, f4]
      rw [f1] at hI
      generalize A * (y + 1) = L at hI ⊢
      generalize B * T x = U at hI f3
      generalize B * x = V at f3 ⊢
      generalize B * C = W at hI f5 ⊢
      omega
    · rw [if_neg hx, Nat.zero_add]
      rw [if_pos (show x % 2 = 0 by omega)] at h2T
      have ee : w + 1 - o = (w - o) + 1 := by omega
      rw [ee, Nat.pow_succ]
      generalize w - o = e at hI ⊢
      generalize 2 ^ e = C at hI ⊢
      generalize 2 ^ w = A at hI ⊢
      generalize 3 ^ o = B at hI ⊢
      have f1 : B * (T x + C) = B * T x + B * C := Nat.mul_add _ _ _
      have f3 : 2 * (B * T x) = B * x := by rw [Nat.mul_left_comm, h2T]
      have f4 : B * (x + C * 2) = B * x + 2 * (B * C) := by
        rw [Nat.mul_add, Nat.mul_comm C 2, Nat.mul_left_comm]
      have f6 : A * 2 * (y + 1) = 2 * (A * (y + 1)) := by
        rw [Nat.mul_comm A 2, Nat.mul_assoc]
      rw [f6, f4]
      rw [f1] at hI
      generalize A * (y + 1) = L at hI ⊢
      generalize B * T x = U at hI f3
      generalize B * x = V at f3 ⊢
      generalize B * C = W at hI ⊢
      omega

/-- **Satz 113 (Minimum).** Präfix-Bedingung am Bahnminimum. -/
theorem min_prefix {μ : Nat} (hmin : ∀ j, μ ≤ Titer j μ) (w : Nat) :
    2 ^ w * (μ + 1) ≤ 3 ^ oddsT w μ * (μ + 2 ^ (w - oddsT w μ)) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hmin w) 1)) (affine_upper w μ)

end Collatz
