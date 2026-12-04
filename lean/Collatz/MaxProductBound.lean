import Collatz.PowerDrop
import Collatz.MinProductBound

/-!
# Satz 161: Produkt-Sandwich und untere Schranke für das Maximum eines Zyklus

Entlang eines Zyklus ist das Produkt der Quotienten `T(x)/x` gleich `1`. Ein ungerader Schritt
multipliziert mit `(3 + 1/x)/2`, ein gerader mit `1/2`. Liegen alle Glieder zwischen `m` und `M`,
so folgt das **Produkt-Sandwich**

  `(3M+1)^O ≤ 2^p · M^O`  und  `2^p · m^O ≤ (3m+1)^O`   (Satz 156 ist die rechte Hälfte).

Die linke Hälfte ist neu. Mit der Bernoulli-Ungleichung `(3M+1)^O ≥ (3M)^O (1 + O/(3M))` folgt
für das Maximum `M` jedes Zyklus

  `O · 3^O ≤ 3 · M · (2^p − 3^O)`,  also  `M ≥ O · 3^(O−1) / (2^p − 3^O)`.

Die bekannte Schranke für jedes Zyklusglied (Satz 93) ist `(3^O − 2^O)/(2^p − 3^O)`. Für das
Maximum ist die neue Schranke um etwa den Faktor `O/3` grösser: Je näher `2^p` an `3^O` liegt
und je mehr ungerade Schritte, desto höher muss der Zyklus hinauf.
-/

namespace Collatz

/-- Produktungleichung nach oben: Bleibt die Bahn höchstens bei `M`, so gilt
`(3M+1)^o · x ≤ 2^k · M^o · T^k(x)`. -/
theorem orbit_maxprod_bound {M : Nat} : ∀ k x, (∀ j, Titer j x ≤ M) →
    (3 * M + 1) ^ oddsT k x * x ≤ 2 ^ k * M ^ oddsT k x * Titer k x := by
  intro k
  induction k with
  | zero =>
    intro x _
    show (3 * M + 1) ^ 0 * x ≤ 2 ^ 0 * M ^ 0 * x
    simp only [Nat.pow_zero, Nat.one_mul, Nat.le_refl]
  | succ k ih =>
    intro x hx
    have hy : ∀ j, Titer j (T x) ≤ M := fun j => hx (j + 1)
    have h := ih (T x) hy
    have hxM : x ≤ M := hx 0
    show (3 * M + 1) ^ ((if x % 2 = 1 then 1 else 0) + oddsT k (T x)) * x ≤
      2 ^ (k + 1) * M ^ ((if x % 2 = 1 then 1 else 0) + oddsT k (T x)) * Titer k (T x)
    generalize hO : oddsT k (T x) = O at h
    generalize hA : Titer k (T x) = A at h
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · rw [if_neg (by omega), Nat.zero_add]
      have hT : T x = x / 2 := by unfold T; rw [if_pos h2]
      rw [hT] at h
      have hx2 : 2 * (x / 2) = x := by omega
      calc (3 * M + 1) ^ O * x = 2 * ((3 * M + 1) ^ O * (x / 2)) := by
              rw [← hx2]; rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; ac_rfl
        _ ≤ 2 * (2 ^ k * M ^ O * A) := Nat.mul_le_mul_left 2 h
        _ = 2 ^ (k + 1) * M ^ O * A := by rw [Nat.pow_succ]; ac_rfl
    · rw [if_pos h2]
      have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
      rw [hT] at h
      have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      have hkey : (3 * M + 1) * x ≤ M * (3 * x + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_left_comm, Nat.mul_assoc]
        exact Nat.add_le_add_left hxM _
      calc (3 * M + 1) ^ (1 + O) * x = (3 * M + 1) ^ O * ((3 * M + 1) * x) := by
              rw [Nat.add_comm 1 O, Nat.pow_succ]; ac_rfl
        _ ≤ (3 * M + 1) ^ O * (M * (3 * x + 1)) := Nat.mul_le_mul_left _ hkey
        _ = (2 * M) * ((3 * M + 1) ^ O * ((3 * x + 1) / 2)) := by
              rw [← hx2]; rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; ac_rfl
        _ ≤ (2 * M) * (2 ^ k * M ^ O * A) := Nat.mul_le_mul_left _ h
        _ = 2 ^ (k + 1) * M ^ (1 + O) * A := by
              rw [Nat.pow_succ, Nat.add_comm 1 O, Nat.pow_succ]; ac_rfl

/-- **Produkt-Sandwich, obere Hälfte.** Liegen alle Glieder eines Zyklus bei höchstens `M`, so
gilt `(3M+1)^O ≤ 2^p · M^O`. -/
theorem cycle_product_bound_le {M x p : Nat} (hx : 0 < x) (hc : Titer p x = x)
    (hmax : ∀ j, Titer j x ≤ M) : (3 * M + 1) ^ oddsT p x ≤ 2 ^ p * M ^ oddsT p x := by
  have h := orbit_maxprod_bound p x hmax
  rw [hc] at h
  exact Nat.le_of_mul_le_mul_right h hx

/-- **Satz 161.** Für jede obere Schranke `M` aller Glieder eines Zyklus (etwa das Maximum) gilt
`O · 3^O + 3^(O+1) · M ≤ 3 · M · 2^p`, also `O · 3^O ≤ 3 M (2^p − 3^O)`. -/
theorem cycle_max_lower {M x p : Nat} (hx : 0 < x) (hc : Titer p x = x)
    (hmax : ∀ j, Titer j x ≤ M) :
    oddsT p x * 3 ^ oddsT p x + 3 ^ (oddsT p x + 1) * M ≤ 3 * M * 2 ^ p := by
  have hM : 0 < M := Nat.lt_of_lt_of_le hx (by have := hmax 0; exact this)
  have hprod := cycle_product_bound_le hx hc hmax
  generalize oddsT p x = O at hprod ⊢
  have hb := bernoulli_gen (3 * M) 1 O
  rw [Nat.mul_one] at hb
  -- (3M)^O (3M + O) ≤ 3M (3M+1)^O ≤ 3M · 2^p · M^O
  have h1 : (3 * M) ^ O * (3 * M + O) ≤ 3 * M * (2 ^ p * M ^ O) :=
    Nat.le_trans hb (Nat.mul_le_mul_left _ hprod)
  rw [Nat.mul_pow] at h1
  have hMO : 0 < M ^ O := Nat.pow_pos hM
  have h2 : (3 ^ O * (3 * M + O)) * M ^ O ≤ (3 * M * 2 ^ p) * M ^ O := by
    calc (3 ^ O * (3 * M + O)) * M ^ O = 3 ^ O * M ^ O * (3 * M + O) := by ac_rfl
      _ ≤ 3 * M * (2 ^ p * M ^ O) := h1
      _ = (3 * M * 2 ^ p) * M ^ O := by ac_rfl
  have h3 := Nat.le_of_mul_le_mul_right h2 hMO
  rw [Nat.mul_add] at h3
  rw [Nat.pow_succ]
  calc O * 3 ^ O + 3 ^ O * 3 * M = 3 ^ O * (3 * M) + 3 ^ O * O := by
        rw [Nat.add_comm]; ac_rfl
    _ ≤ 3 * M * 2 ^ p := h3

end Collatz
