import Collatz.CycleMod8Balance

/-!
# Satz 105: Fluss-Bilanz mod 2^k in jedem Zyklus

Die Bilanzen mod 4 und mod 8 (Sätze 102, 104) sind die ersten beiden Stufen eines
allgemeinen Gesetzes. Für jedes `k` und jeden Rest `r < 2^k` hat die Restklasse
`r mod 2^k` unter `T` genau zwei Urbild-Klassen mod `2^(k+1)`:

* die gerade Klasse `2r` (gerader Schritt `x ↦ x/2`),
* die eindeutige ungerade Klasse `s` mit `3s + 1 ≡ 2r (mod 2^(k+1))`
  (eindeutig, weil 3 modulo jeder Zweierpotenz invertierbar ist).

Also gilt punktweise `[T x ≡ r mod 2^k] = [x ≡ 2r mod 2^(k+1)] + [x ≡ s mod 2^(k+1)]`,
und mit der Verschiebungs-Invarianz (Satz 103) in jedem Zyklus die **Fluss-Bilanz**

  `#{x ≡ r} + #{x ≡ r + 2^k} = #{x ≡ 2r} + #{x ≡ s}`   (alle Reste mod `2^(k+1)`).

In jedem Zyklus ist die Verteilung der Glieder auf die Restklassen mod `2^(k+1)` also
stationär für die durch `T` induzierte Übergangsstruktur, für alle `k` gleichzeitig.
Ehrlich: Die Gleichverteilung erfüllt alle diese Gleichungen, daher schliesst die
Fluss-Bilanz allein keinen Zyklus aus.
-/

namespace Collatz

private theorem coprime_two_pow_three (k : Nat) : Nat.Coprime (2 ^ k) 3 :=
  Nat.Coprime.pow_left k (by decide)

/-- Kürzen von `3·_ + 1` modulo einer zu 3 teilerfremden Zahl. -/
theorem cancel_three {m a s : Nat} (hm : Nat.Coprime m 3) (ha : a < m) (hs : s < m)
    (h : (3 * a + 1) % m = (3 * s + 1) % m) : a = s := by
  rcases Nat.le_total s a with hsa | has
  · have e : (3 * a + 1) - (3 * s + 1) = 3 * (a - s) := by omega
    have h0 := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [e] at h0
    have hd : m ∣ a - s := hm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have e : (3 * s + 1) - (3 * a + 1) = 3 * (s - a) := by omega
    have h0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [e] at h0
    have hd : m ∣ s - a := hm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- `x mod 2M` reduziert `3x+1`. -/
private theorem three_mod (M x : Nat) :
    (3 * x + 1) % (2 * M) = (3 * (x % (2 * M)) + 1) % (2 * M) := by
  have hx := Nat.mod_add_div x (2 * M)
  have e : 3 * x + 1 = (3 * (x % (2 * M)) + 1) + 2 * M * (3 * (x / (2 * M))) := by
    have : 2 * M * (3 * (x / (2 * M))) = 3 * (2 * M * (x / (2 * M))) := Nat.mul_left_comm _ _ _
    omega
  rw [e, Nat.add_mul_mod_self_left]

/-- Punktweise Urbild-Zerlegung mod `2M`. -/
theorem T_flow_point {M r s : Nat} (hcop : Nat.Coprime (2 * M) 3)
    (hs : s % 2 = 1) (hs2 : s < 2 * M) (h3 : (3 * s + 1) % (2 * M) = 2 * r) (x : Nat) :
    (if T x % M = r then 1 else 0)
      = (if x % (2 * M) = 2 * r then 1 else 0) + (if x % (2 * M) = s then 1 else 0) := by
  have hMpos : 0 < M := by omega
  have ha : x % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
  have hpar : x % (2 * M) % 2 = x % 2 := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right 2 M)
  by_cases hx : x % 2 = 0
  · have hT : T x = x / 2 := by unfold T; rw [if_pos hx]
    have hx2 : x = 2 * (x / 2) := by omega
    have hm : x % (2 * M) = 2 * (x / 2 % M) := by
      conv => lhs; rw [hx2]
      exact Nat.mul_mod_mul_left 2 (x / 2) M
    rw [hT, if_neg (show ¬ x % (2 * M) = s by omega)]
    by_cases a : x / 2 % M = r
    · rw [if_pos a, if_pos (show x % (2 * M) = 2 * r by omega)]
    · rw [if_neg a, if_neg (show ¬ x % (2 * M) = 2 * r by omega)]
  · have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg hx]
    have e2 : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
    have hm : (3 * x + 1) % (2 * M) = 2 * ((3 * x + 1) / 2 % M) := by
      conv => lhs; rw [e2]
      exact Nat.mul_mod_mul_left 2 _ M
    have key := three_mod M x
    rw [hT, if_neg (show ¬ x % (2 * M) = 2 * r by omega)]
    by_cases a : (3 * x + 1) / 2 % M = r
    · have : x % (2 * M) = s := cancel_three hcop ha hs2 (by rw [← key, hm, a, h3])
      rw [if_pos a, if_pos this]
    · have : x % (2 * M) ≠ s := by
        intro hxs
        apply a
        have : (3 * x + 1) % (2 * M) = 2 * r := by rw [key, hxs, h3]
        omega
      rw [if_neg a, if_neg this]

/-- Zerlegung einer Restklasse mod `M` in zwei Klassen mod `2M`. -/
theorem mod_split {M r : Nat} (hr : r < M) (x : Nat) :
    (if x % M = r then 1 else 0)
      = (if x % (2 * M) = r then 1 else 0) + (if x % (2 * M) = r + M then 1 else 0) := by
  have hMpos : 0 < M := by omega
  have ha : x % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
  have hmm : x % (2 * M) % M = x % M := Nat.mod_mod_of_dvd x (Nat.dvd_mul_left M 2)
  have hlt : x % M < M := Nat.mod_lt _ hMpos
  have hcase : x % (2 * M) = x % M ∨ x % (2 * M) = x % M + M := by
    have h1 := Nat.mod_add_div (x % (2 * M)) M
    rw [hmm] at h1
    have hq : x % (2 * M) / M < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M 2]; exact ha)
    rcases Nat.lt_or_ge (x % (2 * M) / M) 1 with q | q
    · have : x % (2 * M) / M = 0 := Nat.lt_one_iff.mp q
      rw [this, Nat.mul_zero] at h1; omega
    · have : x % (2 * M) / M = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hq) q
      rw [this, Nat.mul_one] at h1; omega
  by_cases a : x % M = r
  · rw [if_pos a]
    rcases hcase with c | c
    · rw [if_pos (show x % (2 * M) = r by omega), if_neg (show ¬ x % (2 * M) = r + M by omega)]
    · rw [if_neg (show ¬ x % (2 * M) = r by omega), if_pos (show x % (2 * M) = r + M by omega)]
  · rw [if_neg a]
    rcases hcase with c | c
    · rw [if_neg (show ¬ x % (2 * M) = r by omega), if_neg (show ¬ x % (2 * M) = r + M by omega)]
    · rw [if_neg (show ¬ x % (2 * M) = r by omega), if_neg (show ¬ x % (2 * M) = r + M by omega)]

/-- **Satz 105 (Fluss-Bilanz mod 2^(k+1)).** In jedem T-Zyklus gilt für jedes `k`, jeden
Rest `r < 2^k` und den ungeraden Rest `s < 2^(k+1)` mit `3s+1 ≡ 2r (mod 2^(k+1))`:
`#{x ≡ r} + #{x ≡ r + 2^k} = #{x ≡ 2r} + #{x ≡ s}` (Reste mod `2^(k+1)`). -/
theorem cycle_flow {n p : Nat} (hc : Titer p n = n) (k r s : Nat) (hr : r < 2 ^ k)
    (hs : s % 2 = 1) (hs2 : s < 2 ^ (k + 1)) (h3 : (3 * s + 1) % 2 ^ (k + 1) = 2 * r) :
    orbitSumT (fun x => if x % 2 ^ (k + 1) = r then 1 else 0) p n
      + orbitSumT (fun x => if x % 2 ^ (k + 1) = r + 2 ^ k then 1 else 0) p n
    = orbitSumT (fun x => if x % 2 ^ (k + 1) = 2 * r then 1 else 0) p n
      + orbitSumT (fun x => if x % 2 ^ (k + 1) = s then 1 else 0) p n := by
  have hM : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have hcop : Nat.Coprime (2 * 2 ^ k) 3 := by rw [← hM]; exact coprime_two_pow_three _
  rw [hM] at hs2 h3 ⊢
  have h := cycle_shift (fun x => if x % 2 ^ k = r then 1 else 0) hc
  have e1 : (fun x => (fun x => if x % 2 ^ k = r then 1 else 0) (T x))
      = (fun x => (if x % (2 * 2 ^ k) = 2 * r then 1 else 0)
          + (if x % (2 * 2 ^ k) = s then 1 else 0)) := by
    funext x; exact T_flow_point hcop hs hs2 h3 x
  have e2 : (fun x => if x % 2 ^ k = r then 1 else 0)
      = (fun x => (if x % (2 * 2 ^ k) = r then 1 else 0)
          + (if x % (2 * 2 ^ k) = r + 2 ^ k then 1 else 0)) := by
    funext x; exact mod_split hr x
  rw [e1, e2, orbitSumT_add, orbitSumT_add] at h
  omega

end Collatz
