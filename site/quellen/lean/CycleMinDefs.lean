import Collatz.Terras

/-!
# Abstiegsprüfer für Satz 151

`dscChk a len = true` bezeugt: jede Zahl `n` mit `a ≤ n < a + len` und `n ≥ 2` fällt nach
höchstens 200 Schritten von `T` echt unter sich. Die Blöcke stehen in `CycleMinChunk0` bis
`CycleMinChunk15` (je `2^16` Zahlen).
-/

namespace Collatz

/-- `dsc n x f = true` heisst: innerhalb von `f` Schritten fällt die Bahn von `x` unter `n`. -/
def dsc (n : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | x, f + 1 => Nat.blt x n || dsc n (T x) f

theorem dsc_sound {n : Nat} : ∀ f x, dsc n x f = true → ∃ j, Titer j x < n := by
  intro f
  induction f with
  | zero => intro x h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro x h
    have h' : (Nat.blt x n || dsc n (T x) f) = true := h
    rcases Bool.or_eq_true_iff.mp h' with h1 | h1
    · exact ⟨0, Nat.le_of_ble_eq_true h1⟩
    · obtain ⟨j, hj⟩ := ih (T x) h1
      exact ⟨j + 1, hj⟩

/-- Prüft für alle `k < len`: `a + k ≤ 1` oder die Bahn von `a + k` fällt unter `a + k`. -/
def dscChk (a : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (Nat.ble (a + k) 1 || dsc (a + k) (a + k) 200) && dscChk a k

theorem dscChk_sound {a : Nat} : ∀ len, dscChk a len = true →
    ∀ k, k < len → 2 ≤ a + k → ∃ j, Titer j (a + k) < a + k := by
  intro len
  induction len with
  | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ len ih =>
    intro h k hk h2
    have h' := Bool.and_eq_true_iff.mp
      (show ((Nat.ble (a + len) 1 || dsc (a + len) (a + len) 200) && dscChk a len) = true from h)
    rcases Nat.lt_or_ge k len with hlt | hge
    · exact ih h'.2 k hlt h2
    · have hk' : k = len := by omega
      subst hk'
      rcases Bool.or_eq_true_iff.mp h'.1 with h1 | h1
      · exact absurd (Nat.le_of_ble_eq_true h1) (by omega)
      · exact dsc_sound 200 _ h1

theorem dscChk_append {a : Nat} (l1 : Nat) : ∀ l2, dscChk a l1 = true →
    dscChk (a + l1) l2 = true → dscChk a (l1 + l2) = true := by
  intro l2
  induction l2 with
  | zero => intro h _; exact h
  | succ l2 ih =>
    intro h1 h2
    have h2' := Bool.and_eq_true_iff.mp (show ((Nat.ble (a + l1 + l2) 1 ||
      dsc (a + l1 + l2) (a + l1 + l2) 200) && dscChk (a + l1) l2) = true from h2)
    show ((Nat.ble (a + (l1 + l2)) 1 || dsc (a + (l1 + l2)) (a + (l1 + l2)) 200)
      && dscChk a (l1 + l2)) = true
    rw [← Nat.add_assoc]
    exact Bool.and_eq_true_iff.mpr ⟨h2'.1, ih h1 h2'.2⟩

end Collatz
