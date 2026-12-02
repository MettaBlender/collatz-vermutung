import Collatz.StoppingAgree22

/-!
# Satz 143: Elementare Lücke 72023 und Stoppzeit-Gleichheit bis Fensterlänge 44

Nächste Stufe der Lückenleiter (Sätze 138, 140, 141), weiterhin ohne Baker:
Ist `k ≥ 17` und `3^O < 2^k`, so ist `2^k − 3^O ≥ 72023`. Scharf: `2^17 − 3^10 = 72023`.

Beweis durch Kongruenzen modulo `M = 2^17 · N` mit `N = 17 · 257 · 65537`
(`N` teilt `2^32 − 1`, und `3` hat modulo `M` die Ordnung `65536`):
Wäre `2^k = 3^O + d` mit `1 ≤ d < 72023`, so ist mit `r = 3^O mod M` und
`e = 2^(k−17) mod N` genau `r + d = 2^17 · e`. Also liegt `r mod 2^17` über `59049`, und
`q = ⌊r / 2^17⌋ + 1 = e` erfüllt `q^32 ≡ 1 (mod N)` und ist eine Potenz von 2 modulo `N`.
Eine Prüfung über alle `65536` Restklassen von `O` (in 16 Blöcken zu je 4096, mit `decide`)
zeigt, dass das nie eintritt. Das ist eine Aussage über alle `k` und `O`, die endliche Prüfung
läuft über Restklassen.

Folgerungen mit Satz 135: Für `k ≥ 17` und höchstens 27 ungerade Schritte fällt jedes
`n ≥ 2^k`. Zusammen mit Satz 142: Für jede Fensterlänge `1 ≤ k ≤ 44` und jedes `n ≥ 2^k`
gilt `T^k(n) < n ⟺ 3^o < 2^k` (Terras' Koeffizienten-Stoppzeit-Äquivalenz in diesem Bereich).
Ehrlich: Jede Stufe deckt nur endlich viele `O` ab; für alle `O` bräuchte man eine mit
`(3/2)^O` wachsende Lücke (Baker).
-/

namespace Collatz

/-- Hilfsprüfung: `q` ist keine der Zahlen `2^b mod N` für `b < n`. -/
def pg7_npow (q : Nat) : Nat → Bool
  | 0 => true
  | b + 1 => (q != 2 ^ b % 286331153) && pg7_npow q b

/-- Die Bedingung pro Restklasse `r = 3^O mod M`. -/
def pg7_ok (r : Nat) : Bool :=
  r % 131072 ≤ 59049 || (r / 131072 + 1) ^ 32 % 286331153 != 1 ||
    pg7_npow (r / 131072 + 1) 32

/-- Prüft `pg7_ok` für `r, 3r, 9r, …` (modulo `M`), `n` Schritte. -/
def pg7_chk : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, r => pg7_ok r && pg7_chk n (r * 3 % 37529996886016)

private theorem pg7_npow_sound (q : Nat) : ∀ n, pg7_npow q n = true →
    ∀ b, b < n → q ≠ 2 ^ b % 286331153 := by
  intro n
  induction n with
  | zero => intro _ b hb; omega
  | succ n ih =>
    intro h b hb
    simp only [pg7_npow, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases hbn : b = n
    · subst hbn; exact h.1
    · exact ih h.2 b (by omega)

private theorem pg7_chk_sound : ∀ n r, r < 37529996886016 → pg7_chk n r = true →
    ∀ i, i < n → pg7_ok (r * 3 ^ i % 37529996886016) = true := by
  intro n
  induction n with
  | zero => intro _ _ _ i hi; omega
  | succ n ih =>
    intro r hr h i hi
    simp only [pg7_chk, Bool.and_eq_true] at h
    cases i with
    | zero => rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hr]; exact h.1
    | succ i =>
      have := ih (r * 3 % 37529996886016) (Nat.mod_lt _ (by decide)) h.2 i (by omega)
      rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ'] at this
      exact this

private theorem pg7_c0 : pg7_chk 4096 (3 ^ (4096 * 0) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c1 : pg7_chk 4096 (3 ^ (4096 * 1) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c2 : pg7_chk 4096 (3 ^ (4096 * 2) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c3 : pg7_chk 4096 (3 ^ (4096 * 3) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c4 : pg7_chk 4096 (3 ^ (4096 * 4) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c5 : pg7_chk 4096 (3 ^ (4096 * 5) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c6 : pg7_chk 4096 (3 ^ (4096 * 6) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c7 : pg7_chk 4096 (3 ^ (4096 * 7) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c8 : pg7_chk 4096 (3 ^ (4096 * 8) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c9 : pg7_chk 4096 (3 ^ (4096 * 9) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c10 : pg7_chk 4096 (3 ^ (4096 * 10) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c11 : pg7_chk 4096 (3 ^ (4096 * 11) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c12 : pg7_chk 4096 (3 ^ (4096 * 12) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c13 : pg7_chk 4096 (3 ^ (4096 * 13) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c14 : pg7_chk 4096 (3 ^ (4096 * 14) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_c15 : pg7_chk 4096 (3 ^ (4096 * 15) % 37529996886016) = true := by
  decide +kernel

private theorem pg7_chunks : ∀ j, j < 16 →
    pg7_chk 4096 (3 ^ (4096 * j) % 37529996886016) = true := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact pg7_c0
  · exact pg7_c1
  · exact pg7_c2
  · exact pg7_c3
  · exact pg7_c4
  · exact pg7_c5
  · exact pg7_c6
  · exact pg7_c7
  · exact pg7_c8
  · exact pg7_c9
  · exact pg7_c10
  · exact pg7_c11
  · exact pg7_c12
  · exact pg7_c13
  · exact pg7_c14
  · exact pg7_c15

private theorem pg7_all (i : Nat) (hi : i < 65536) :
    pg7_ok (3 ^ i % 37529996886016) = true := by
  have hc := pg7_chunks (i / 4096) (by omega)
  have := pg7_chk_sound 4096 _ (Nat.mod_lt _ (by decide)) hc (i % 4096) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_mul_mod, ← Nat.pow_add, Nat.div_add_mod] at this
  exact this

private theorem pg7_pow_mod_period {b n M : Nat} (h : b ^ n % M = 1) (x : Nat) :
    b ^ x % M = b ^ (x % n) % M := by
  have hx : b ^ x = (b ^ n) ^ (x / n) * b ^ (x % n) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  have h1 : 1 % M = 1 := by rw [← h, Nat.mod_mod]
  rw [hx, Nat.mul_mod, Nat.pow_mod, h, Nat.one_pow, h1, Nat.one_mul, Nat.mod_mod]

private theorem pg7_two_pow_ne_zero : ∀ b, b < 32 → 2 ^ b % 286331153 ≠ 0 := by
  decide

/-- Elementare Lücke 72023: `k ≥ 17`, `3^O < 2^k` ⇒ `3^O + 72023 ≤ 2^k`. -/
theorem power_gap_72023 {k O : Nat} (hk : 17 ≤ k) (h : 3 ^ O < 2 ^ k) :
    3 ^ O + 72023 ≤ 2 ^ k := by
  apply Nat.le_of_not_lt
  intro hlt
  have h3 : 3 ^ O % 37529996886016 = 3 ^ (O % 65536) % 37529996886016 :=
    pg7_pow_mod_period (by decide +kernel) O
  have h2 : 2 ^ (k - 17) % 286331153 = 2 ^ ((k - 17) % 32) % 286331153 :=
    pg7_pow_mod_period (by decide) (k - 17)
  have hk2 : 2 ^ k = 131072 * 2 ^ (k - 17) := by
    rw [show (131072 : Nat) = 2 ^ 17 by rfl, ← Nat.pow_add]; congr 1; omega
  have hok := pg7_all (O % 65536) (Nat.mod_lt _ (by decide))
  rw [← h3] at hok
  have he0 := pg7_two_pow_ne_zero ((k - 17) % 32) (Nat.mod_lt _ (by decide))
  rw [← h2] at he0
  have hdivO := Nat.div_add_mod (3 ^ O) 37529996886016
  have hdiv2 := Nat.div_add_mod (2 ^ (k - 17)) 286331153
  have hrlt := Nat.mod_lt (3 ^ O) (show 0 < 37529996886016 by decide)
  have helt := Nat.mod_lt (2 ^ (k - 17)) (show 0 < 286331153 by decide)
  generalize 3 ^ O / 37529996886016 = t at hdivO
  generalize 2 ^ (k - 17) / 286331153 = s at hdiv2
  generalize hr : 3 ^ O % 37529996886016 = r at hok hdivO hrlt
  generalize he : 2 ^ (k - 17) % 286331153 = e at he0 hdiv2 helt h2
  have hre : r + (2 ^ k - 3 ^ O) = 131072 * e := by omega
  simp only [pg7_ok, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
  have hq : r / 131072 + 1 = e := by omega
  rw [hq] at hok
  rcases hok with (hA | hB) | hC
  · omega
  · apply hB
    rw [← he, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod]
    rw [show (2 ^ 32 % 286331153 : Nat) = 1 by decide, Nat.one_pow]
  · exact pg7_npow_sound e 32 hC ((k - 17) % 32) (Nat.mod_lt _ (by decide)) h2

private theorem pg7_small : ∀ O, O < 28 → 3 ^ O < 72024 * 2 ^ O := by
  decide

/-- Das Prinzip des kleinsten Vertreters für höchstens 27 ungerade Schritte. -/
theorem smallest_rep_27_odds {k n : Nat} (hk : 17 ≤ k) (h3 : 3 ^ oddsT k n < 2 ^ k)
    (ho : oddsT k n ≤ 27) (hn : 2 ^ k ≤ n) : Titer k n < n := by
  apply smallest_rep_descent h3 _ hn
  have hgap := power_gap_72023 hk h3
  generalize hO : oddsT k n = O at *
  have hsmall := pg7_small O (by omega)
  have h14 : 72024 ≤ 2 ^ k - 3 ^ O + 1 := by omega
  have := Nat.mul_le_mul_right (2 ^ O) h14
  omega

private theorem pg7_odds_le {k O : Nat} (hk : k ≤ 44) (h : 3 ^ O < 2 ^ k) : O ≤ 27 := by
  apply Nat.le_of_not_lt
  intro hO
  have h1 : 3 ^ 28 ≤ 3 ^ O := Nat.pow_le_pow_right (by decide) hO
  have h2 : 2 ^ k ≤ 2 ^ 44 := Nat.pow_le_pow_right (by decide) hk
  have : (2 : Nat) ^ 44 < 3 ^ 28 := by decide
  omega

/-- Hinreichende Richtung bis Fensterlänge 44. -/
theorem descent_of_coeff_upto44 {k n : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 44)
    (h3 : 3 ^ oddsT k n < 2 ^ k) (hn : 2 ^ k ≤ n) : Titer k n < n := by
  by_cases hk17 : 17 ≤ k
  · exact smallest_rep_27_odds hk17 h3 (pg7_odds_le hk h3) hn
  · exact descent_of_coeff_upto22 hk1 (by omega) h3 hn

private theorem pg7_coeff_of_descent {n j : Nat} (h : Titer j n < n) :
    3 ^ oddsT j n < 2 ^ j := by
  have f := Titer_formula j n
  have h1 : 2 ^ j * Titer j n < 2 ^ j * n :=
    Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
  apply Nat.lt_of_not_le
  intro hle
  have := Nat.mul_le_mul_right n hle
  omega

/-- **Stoppzeit = Koeffizienten-Stoppzeit bis Fensterlänge 44**. -/
theorem descent_iff_coeff_upto44 {k n : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 44) (hn : 2 ^ k ≤ n) :
    Titer k n < n ↔ 3 ^ oddsT k n < 2 ^ k :=
  ⟨pg7_coeff_of_descent, fun h3 => descent_of_coeff_upto44 hk1 hk h3 hn⟩

/-- Am Minimum einer Bahn mit `m ≥ 2^44` ist jedes Anfangsfenster der Länge `1..44`
nicht kontrahierend. -/
theorem min_windows_upto44 {m k : Nat} (hmin : ∀ j, m ≤ Titer j m) (hk1 : 1 ≤ k)
    (hk : k ≤ 44) (hm : 2 ^ 44 ≤ m) : 2 ^ k ≤ 3 ^ oddsT k m := by
  apply Nat.le_of_not_lt
  intro h3
  have h2 : 2 ^ k ≤ 2 ^ 44 := Nat.pow_le_pow_right (by decide) hk
  have := descent_of_coeff_upto44 hk1 hk h3 (by omega)
  have := hmin k
  omega

end Collatz
