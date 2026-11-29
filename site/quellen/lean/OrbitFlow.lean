import Collatz.CycleFlow

/-!
# Satz 106: Fluss-Bilanz für beliebige Bahnstücke

Satz 105 gilt nicht nur für Zyklen. Für **jedes** Bahnstück `n, T n, …, T^(k-1) n` gilt die
Fluss-Bilanz mod `2^(j+1)` exakt bis auf die beiden Randglieder:

  `#{x ≡ r} + #{x ≡ r + 2^j} + [T^k n ≡ r mod 2^j] = #{x ≡ 2r} + #{x ≡ s} + [n ≡ r mod 2^j]`.

Insbesondere weicht in jeder Bahn, auch in einer hypothetisch divergenten, jede
Flussgleichung um höchstens 1 ab, unabhängig von der Länge des Bahnstücks. Die
Restklassen-Statistik jeder Bahn ist also auf allen 2-adischen Stufen gleichzeitig
fast stationär. Ehrlich: Auch das ist eine Konsistenzbedingung; sie allein erzwingt
weder Beschränktheit noch Abstieg.
-/

namespace Collatz

/-- **Satz 106.** Fluss-Bilanz für ein beliebiges Bahnstück der Länge `k`. -/
theorem orbit_flow (n k j r s : Nat) (hr : r < 2 ^ j)
    (hs : s % 2 = 1) (hs2 : s < 2 ^ (j + 1)) (h3 : (3 * s + 1) % 2 ^ (j + 1) = 2 * r) :
    orbitSumT (fun x => if x % 2 ^ (j + 1) = r then 1 else 0) k n
      + orbitSumT (fun x => if x % 2 ^ (j + 1) = r + 2 ^ j then 1 else 0) k n
      + (if Titer k n % 2 ^ j = r then 1 else 0)
    = orbitSumT (fun x => if x % 2 ^ (j + 1) = 2 * r then 1 else 0) k n
      + orbitSumT (fun x => if x % 2 ^ (j + 1) = s then 1 else 0) k n
      + (if n % 2 ^ j = r then 1 else 0) := by
  have hM : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
  have hcop : Nat.Coprime (2 * 2 ^ j) 3 := by rw [← hM]; exact Nat.Coprime.pow_left _ (by decide)
  rw [hM] at hs2 h3 ⊢
  have h := orbit_shift (fun x => if x % 2 ^ j = r then 1 else 0) k n
  have e1 : (fun x => (fun x => if x % 2 ^ j = r then 1 else 0) (T x))
      = (fun x => (if x % (2 * 2 ^ j) = 2 * r then 1 else 0)
          + (if x % (2 * 2 ^ j) = s then 1 else 0)) := by
    funext x; exact T_flow_point hcop hs hs2 h3 x
  have e2 : (fun x => if x % 2 ^ j = r then 1 else 0)
      = (fun x => (if x % (2 * 2 ^ j) = r then 1 else 0)
          + (if x % (2 * 2 ^ j) = r + 2 ^ j then 1 else 0)) := by
    funext x; exact mod_split hr x
  have q1 : orbitSumT (fun x => (fun x => if x % 2 ^ j = r then 1 else 0) (T x)) k n
      = orbitSumT (fun x => if x % (2 * 2 ^ j) = 2 * r then 1 else 0) k n
        + orbitSumT (fun x => if x % (2 * 2 ^ j) = s then 1 else 0) k n := by
    rw [e1, orbitSumT_add]
  have q2 : orbitSumT (fun x => if x % 2 ^ j = r then 1 else 0) k n
      = orbitSumT (fun x => if x % (2 * 2 ^ j) = r then 1 else 0) k n
        + orbitSumT (fun x => if x % (2 * 2 ^ j) = r + 2 ^ j then 1 else 0) k n := by
    rw [e2, orbitSumT_add]
  rw [q1, q2] at h
  omega

end Collatz
