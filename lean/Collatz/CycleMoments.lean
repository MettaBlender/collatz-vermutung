import Collatz.Terras

/-!
# Satz 97: Master-Momenten-Identität für T-Zyklen

Für jede Funktion `f : ℕ → ℕ` setzen wir `F(x) = f(x)` für gerades `x` und
`F(x) = f(3x+1)` für ungerades `x`. Wegen `2·T(x) = x` bzw. `= 3x + 1` ist `F(x) = f(2·T(x))`.
Teleskopieren über die Bahn ergibt

  `Σ_{j<k} F(n_j) + f(2n) = Σ_{j<k} f(2 n_j) + f(2·T^k(n))`,

und für jeden Zyklus `T^p(n) = n` die **Master-Identität**

  `Σ_{j<p} F(n_j) = Σ_{j<p} f(2 n_j)`.

Spezialfall `f(x) = x^d` (für jedes `d`):

  `Σ_{gerade} n_j^d + Σ_{ungerade} (3n_j + 1)^d = 2^d · Σ_j n_j^d`.

Für `d = 1` ist das Satz 95, für `d = 2` Satz 96. Es ist eine unendliche Familie exakter
Bedingungen; ehrlich: Sie drückt nur die Zyklus-Invarianz aus und schliesst allein keinen
Zyklus aus.
-/

namespace Collatz

/-- Summe `Σ_{j<k} g(n_j)` über die T-Bahn von `n`. -/
def orbitSumT (g : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => g n + orbitSumT g k (T n)

theorem two_mul_T (x : Nat) : 2 * T x = if x % 2 = 0 then x else 3 * x + 1 := by
  unfold T
  split <;> omega

theorem orbit_master (f : Nat → Nat) : ∀ k n,
    orbitSumT (fun x => f (2 * T x)) k n + f (2 * n)
      = orbitSumT (fun x => f (2 * x)) k n + f (2 * Titer k n) := by
  intro k
  induction k with
  | zero => intro n; simp [orbitSumT, Titer]
  | succ k ih =>
    intro n
    have h := ih (T n)
    simp only [orbitSumT, Titer]
    omega

/-- **Satz 97.** Master-Identität: für jedes `f` und jeden T-Zyklus. -/
theorem cycle_master (f : Nat → Nat) {n p : Nat} (hc : Titer p n = n) :
    orbitSumT (fun x => if x % 2 = 0 then f x else f (3 * x + 1)) p n
      = orbitSumT (fun x => f (2 * x)) p n := by
  have h := orbit_master f p n
  rw [hc] at h
  have e : (fun x => f (2 * T x)) = (fun x => if x % 2 = 0 then f x else f (3 * x + 1)) := by
    funext x
    rw [two_mul_T]
    split <;> rfl
  rw [e] at h
  omega

theorem orbitSumT_mul (c : Nat) (g : Nat → Nat) : ∀ k n,
    orbitSumT (fun x => c * g x) k n = c * orbitSumT g k n := by
  intro k
  induction k with
  | zero => intro n; simp [orbitSumT]
  | succ k ih => intro n; simp only [orbitSumT, ih, Nat.mul_add]

/-- Potenz-Momente: für jedes `d` und jeden T-Zyklus
`Σ_{gerade} n_j^d + Σ_{ungerade} (3n_j+1)^d = 2^d · Σ_j n_j^d`. -/
theorem cycle_power_moment (d : Nat) {n p : Nat} (hc : Titer p n = n) :
    orbitSumT (fun x => if x % 2 = 0 then x ^ d else (3 * x + 1) ^ d) p n
      = 2 ^ d * orbitSumT (fun x => x ^ d) p n := by
  rw [cycle_master (fun x => x ^ d) hc, ← orbitSumT_mul]
  congr 1
  funext x
  exact Nat.mul_pow 2 x d

end Collatz
