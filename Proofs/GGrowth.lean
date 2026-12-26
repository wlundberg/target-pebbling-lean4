import GLower

/-!
Comparison of the grid bounds. Here n = d − 1 counts the steps
between the first and last interior layers.
-/
namespace GP

private theorem cap_eq (n : ℕ) : cap n = 8 * 2^n + 9 * n + 39 := by
  unfold cap
  omega

/-- Rounding the uniform source piles loses at most 136 in the scaled bound. -/
theorem floor_bound (n : ℕ) :
    144 * 2^n ≤ 17 * (9 * pile n + 1) + 136 := by
  unfold pile
  omega

/-- The gap is positive starting with nine interior layers. -/
theorem separation (n : ℕ) (h : 8 ≤ n) : cap n < 9 * pile n + 1 := by
  have large : 153 * n + 799 < 8 * 2^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ]
      omega
  rw [cap_eq]
  have := floor_bound n
  omega

private theorem quadratic (n : ℕ) (h : 4 ≤ n) : n * n ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have := Nat.mul_le_mul_right k hk
    rw [pow_succ, Nat.add_mul, Nat.mul_add]
    omega

set_option maxRecDepth 8192 in
/-- Each nonnegative rational below 18/17 is eventually strictly below
the ratio of the split lower bound to the stacked upper bound. -/
theorem eventual (a b : ℕ) (h : 17 * a < 18 * b) :
    ∃ N, ∀ n ≥ N, a * cap n < b * (9 * pile n + 1) := by
  refine ⟨663 * a + 136 * b + 4, ?_⟩
  intro n hn
  have large : 153 * a * n + 663 * a + 136 * b < 2^n := by
    have := Nat.mul_le_mul_right n hn
    have := quadratic n (by omega)
    simp only [Nat.add_mul, Nat.mul_assoc] at *
    omega
  have lead : 136 * a * 2^n + 8 * 2^n ≤ 144 * b * 2^n := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have lower := Nat.mul_le_mul_left b (floor_bound n)
  rw [cap_eq]
  apply Nat.lt_of_mul_lt_mul_left (a := 17)
  simp only [Nat.mul_add] at lower ⊢
  ring_nf at lower lead large ⊢
  omega

end GP
