import FLower

/-!
Numerical comparison of the two bounds. The index n is d−1, where d is
the number of interior layers. The eventual rational comparison avoids
any rounding of the lower limit 24/23.
-/

namespace FP

private theorem cap_eq (n : ℕ) : cap n false = 8 * 2^n + 180 * n + 219 := by
  simp [cap, order]
  omega

private theorem floor_bound (n : ℕ) :
    192 * 2^n ≤ 23 * (12 * pile n + 1) + 253 := by
  unfold pile
  omega

/-- At d = 14 the lower bound is already strictly greater than the upper bound. -/
theorem separation (n : ℕ) (h : 13 ≤ n) : cap n false < 12 * pile n + 1 := by
  have large : 4140 * n + 5290 < 8 * 2^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ]
      omega
  rw [cap_eq]
  have := floor_bound n
  omega

/-- A concrete exponential gap for all d ≥ 16. -/
theorem gap_at (n : ℕ) (h : 15 ≤ n) :
    cap n false + 2^n / 4 ≤ 12 * pile n + 1 := by
  have large : 16560 * n + 21160 ≤ 9 * 2^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ]
      omega
  rw [cap_eq]
  have := floor_bound n
  omega

theorem gap : ∃ N, ∀ n ≥ N, cap n false + 2^n / 4 ≤ 12 * pile n + 1 :=
  ⟨15, gap_at⟩

private theorem quadratic (n : ℕ) (h : 4 ≤ n) : n * n ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have := Nat.mul_le_mul_right k hk
    rw [pow_succ, Nat.add_mul, Nat.mul_add]
    omega

set_option maxRecDepth 8192 in
/-- Every positive-denominator rational strictly below 24/23 is eventually
strictly below the ratio of the split lower bound to the stacked upper bound. -/
theorem eventual (a b : ℕ) (h : 23 * a < 24 * b) :
    ∃ N, ∀ n ≥ N, a * cap n false < b * (12 * pile n + 1) := by
  refine ⟨5037 * a + 253 * b + 4, ?_⟩
  intro n hn
  have large : 4140 * a * n + 5037 * a + 253 * b < 2^n := by
    have := Nat.mul_le_mul_right n hn
    have := quadratic n (by omega)
    simp only [Nat.add_mul, Nat.mul_assoc] at *
    omega
  have lead : 184 * a * 2^n + 8 * 2^n ≤ 192 * b * 2^n := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have lower := Nat.mul_le_mul_left b (floor_bound n)
  rw [cap_eq]
  apply Nat.lt_of_mul_lt_mul_left (a := 23)
  simp only [Nat.mul_add] at lower ⊢
  ring_nf at lower lead large ⊢
  omega

end FP
