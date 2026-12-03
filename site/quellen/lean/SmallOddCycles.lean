import Collatz.WordTD

/-!
# Zyklen mit höchstens zwei ungeraden Schritten sind trivial (für jede Länge `p`)

Anwendung von Satz 147: Ein Zyklus der Länge `p` mit `O` ungeraden Schritten erfüllt
`D ∣ c(w)` mit `D = 2^p − 3^O` (ungerade). Für kleine `O` ist `c(w)` explizit:

* `O = 1`: `c(w) = 2^i`. Ein ungerader Teiler einer Zweierpotenz ist `1`, also `2^p = 4`.
* `O = 2`: `c(w) = 3·2^i + 2^j` mit `i < j < p`. Dann teilt `D` auch `3 + 2^{j−i}`, und
  `3 + 2^{j−i} ≤ 3 + 2^{p−1} < 2^p − 9` sobald `p ≥ 5`. Es bleibt nur `p = 4`, `D = 7`.

Ergebnis: Jedes Glied eines Zyklus mit höchstens zwei ungeraden Schritten ist `1` oder `2`.
Das gilt für alle Längen `p` zugleich, ganz ohne Rechenschranke.
-/

namespace Collatz

private theorem so_cW_zero : ∀ v : List Bool, onesW v = 0 → cW v = 0
  | [], _ => rfl
  | b :: v, h => by
    cases b
    · show 0 + 2 * cW v = 0
      have : onesW v = 0 := by have h' : 0 + onesW v = 0 := h; omega
      rw [so_cW_zero v this]
    · have h' : 1 + onesW v = 0 := h
      omega

/-- Ein Wort mit genau einer Eins hat den c-Wert `2^i` mit `i < p`. -/
theorem cW_one_odd : ∀ v : List Bool, onesW v = 1 → ∃ i, i < v.length ∧ cW v = 2 ^ i
  | [], h => absurd h (by decide)
  | b :: v, h => by
    cases b
    · have h1 : onesW v = 1 := by have h' : 0 + onesW v = 1 := h; omega
      obtain ⟨i, hi, hc⟩ := cW_one_odd v h1
      refine ⟨i + 1, by show i + 1 < v.length + 1; omega, ?_⟩
      show 0 + 2 * cW v = 2 ^ (i + 1)
      rw [hc, Nat.pow_succ]; omega
    · have h0 : onesW v = 0 := by have h' : 1 + onesW v = 1 := h; omega
      refine ⟨0, Nat.succ_pos _, ?_⟩
      show 3 ^ onesW v + 2 * cW v = 2 ^ 0
      rw [so_cW_zero v h0, h0]

/-- Ein Wort mit genau zwei Einsen hat den c-Wert `3·2^i + 2^j` mit `i < j < p`. -/
theorem cW_two_odd : ∀ v : List Bool, onesW v = 2 →
    ∃ i j, i < j ∧ j < v.length ∧ cW v = 3 * 2 ^ i + 2 ^ j
  | [], h => absurd h (by decide)
  | b :: v, h => by
    cases b
    · have h2 : onesW v = 2 := by have h' : 0 + onesW v = 2 := h; omega
      obtain ⟨i, j, hij, hj, hc⟩ := cW_two_odd v h2
      refine ⟨i + 1, j + 1, by omega, by show j + 1 < v.length + 1; omega, ?_⟩
      show 0 + 2 * cW v = 3 * 2 ^ (i + 1) + 2 ^ (j + 1)
      rw [hc, Nat.pow_succ, Nat.pow_succ]
      rw [Nat.mul_add, Nat.zero_add, Nat.mul_comm 2 (3 * 2 ^ i), Nat.mul_assoc,
        Nat.mul_comm 2 (2 ^ j)]
    · have h1 : onesW v = 1 := by have h' : 1 + onesW v = 2 := h; omega
      obtain ⟨i, hi, hc⟩ := cW_one_odd v h1
      refine ⟨0, i + 1, by omega, by show i + 1 < v.length + 1; omega, ?_⟩
      show 3 ^ onesW v + 2 * cW v = 3 * 2 ^ 0 + 2 ^ (i + 1)
      rw [h1, hc, Nat.pow_succ]; omega

/-- Ein ungerader Teiler von `2·a` teilt `a`. -/
private theorem so_odd_dvd_two_mul {D a : Nat} (hD : D % 2 = 1) (h : D ∣ 2 * a) : D ∣ a := by
  obtain ⟨k, hk⟩ := h
  have hk2 : k % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · exact h0
    · exfalso
      have : (D * k) % 2 = 1 := by rw [Nat.mul_mod, hD, h1]
      rw [← hk] at this; omega
  obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
  exact ⟨k', by rw [Nat.mul_left_comm] at hk; omega⟩

private theorem so_odd_dvd_two_pow_mul {D : Nat} (hD : D % 2 = 1) :
    ∀ i a, D ∣ 2 ^ i * a → D ∣ a := by
  intro i
  induction i with
  | zero => intro a h; rw [Nat.pow_zero, Nat.one_mul] at h; exact h
  | succ i ih =>
    intro a h
    apply ih
    apply so_odd_dvd_two_mul hD
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc] at h
    exact h

private theorem so_pow_le : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b := by
  intro a b h
  exact Nat.pow_le_pow_right (by decide) h

/-- **Satz 148: Zyklen mit höchstens zwei ungeraden Schritten sind trivial.** Ist `x ≥ 1` ein
Glied eines Zyklus der Länge `p ≥ 1` mit `oddsT p x ≤ 2`, so ist `x ≤ 2`. Das gilt für jede
Länge `p`. -/
theorem cycle_two_odds_trivial {x p : Nat} (hp : 0 < p) (hx : 0 < x)
    (hc : Titer p x = x) (hO : oddsT p x ≤ 2) : x ≤ 2 := by
  have hlt := cycle_three_pow_lt hp hx hc
  have hDodd := cycle_D_odd hp hlt
  have eq := cycle_equation hc
  obtain ⟨hcw, how⟩ := cW_parVec p x
  have hlen : (parVec p x).length = p := parVec_length p x
  have hDpos : 0 < 2 ^ p - 3 ^ oddsT p x := by omega
  rcases Nat.lt_or_ge (oddsT p x) 1 with h0 | h1
  · -- O = 0: x · (2^p − 1) = 0, unmöglich
    have hO0 : oddsT p x = 0 := by omega
    have hcz : cT p x = 0 := by
      rw [← hcw]; exact so_cW_zero _ (by rw [how]; exact hO0)
    rw [hcz] at eq
    have : x * (2 ^ p - 3 ^ oddsT p x) > 0 := Nat.mul_pos hx hDpos
    omega
  rcases Nat.lt_or_ge (oddsT p x) 2 with h2 | h2
  · -- O = 1
    have hO1 : oddsT p x = 1 := by omega
    obtain ⟨i, hi, hci⟩ := cW_one_odd (parVec p x) (by rw [how]; exact hO1)
    rw [hlen] at hi
    rw [hcw] at hci
    have hdv : (2 ^ p - 3 ^ oddsT p x) ∣ 2 ^ i * 1 := ⟨x, by rw [Nat.mul_one, ← hci, ← eq,
      Nat.mul_comm]⟩
    have hD1 := Nat.le_of_dvd (by decide) (so_odd_dvd_two_pow_mul hDodd i 1 hdv)
    rw [hO1] at hD1 eq hlt
    -- 2^p − 3 ≤ 1, also 2^p ≤ 4, also p ≤ 2
    have hp2 : p ≤ 2 := by
      rcases Nat.lt_or_ge p 3 with h | h
      · omega
      · have := so_pow_le h; simp only [Nat.pow_succ, Nat.pow_zero] at this; omega
    have hi' : 2 ^ i ≤ 2 := by
      have := so_pow_le (show i ≤ 1 by omega); simpa using this
    have hD : 1 ≤ 2 ^ p - 3 ^ 1 := by omega
    have : x ≤ x * (2 ^ p - 3 ^ 1) := Nat.le_mul_of_pos_right x hD
    rw [eq, hci] at this
    omega
  · -- O = 2
    have hO2 : oddsT p x = 2 := by omega
    obtain ⟨i, j, hij, hj, hci⟩ := cW_two_odd (parVec p x) (by rw [how]; exact hO2)
    rw [hlen] at hj
    rw [hcw] at hci
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    have hsplit : 3 * 2 ^ i + 2 ^ (i + d) = 2 ^ i * (3 + 2 ^ d) := by
      rw [Nat.pow_add, Nat.mul_add, Nat.mul_comm 3]
    have hdv : (2 ^ p - 3 ^ oddsT p x) ∣ 2 ^ i * (3 + 2 ^ d) :=
      ⟨x, by rw [← hsplit, ← hci, ← eq, Nat.mul_comm]⟩
    have hD := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 3 _))
      (so_odd_dvd_two_pow_mul hDodd i _ hdv)
    rw [hO2] at hD eq hlt
    have hd : 2 ^ d ≤ 2 ^ (p - 1) := so_pow_le (by omega)
    have hp1 : 2 ^ p = 2 * 2 ^ (p - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    -- 2^p − 9 ≤ 3 + 2^(p−1) und 9 < 2^p erzwingen 2^(p−1) = 8, also p = 4
    have h8 : 2 ^ (p - 1) ≤ 12 := by omega
    have h8' : 4 < 2 ^ (p - 1) := by omega
    have hp4 : p - 1 = 3 := by
      rcases Nat.lt_or_ge (p - 1) 4 with h | h
      · rcases Nat.lt_or_ge (p - 1) 3 with h' | h'
        · have := so_pow_le (show p - 1 ≤ 2 by omega); simp at this <;> omega
        · omega
      · have := so_pow_le h; simp at this <;> omega
    rw [hp4] at hp1
    have hp1' : 2 ^ p = 16 := by rw [hp1]
    have hD7 : 2 ^ p - 3 ^ 2 = 7 := by rw [hp1']
    rw [hD7] at eq
    have hj3 : i + d ≤ 3 := by omega
    have hi2 : i ≤ 2 := by omega
    have e1 : 2 ^ (i + d) ≤ 8 := by have := so_pow_le hj3; simpa using this
    have e2 : 2 ^ i ≤ 4 := by have := so_pow_le hi2; simpa using this
    omega

/-- Beispiel: Der triviale Zyklus, zweimal durchlaufen, hat zwei ungerade Schritte. -/
example : Titer 4 1 = 1 ∧ oddsT 4 1 = 2 := by decide

end Collatz
