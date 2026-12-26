import FThreshold
import FDistance

/-! Results for both families. The number of interior layers in the paper
is d = n + 1 and r = true means that duplicate labels have been removed. -/
namespace FP

theorem lower (n : ℕ) (r : Bool) :
    12 * pile n + 1 ≤ targetNumber (demand n r) := by
  obtain ⟨C,h,f⟩ := obstruction n r
  by_contra! h'
  exact f (target_spec _ C (by omega))

theorem positive (n : ℕ) (r : Bool) : 0 < pebblingNumber n r 2 := by
  have := lower n r
  have := twice n r
  omega

theorem smaller (n : ℕ) (r : Bool) : cap n r ≤ cap n false := by
  cases r <;> simp [cap, order]; omega

theorem family (n : ℕ) (r : Bool) (h : 13 ≤ n) :
    Fintype.card (V n r) = order n r ∧ Diameter n r (n+2) ∧
    (∀ x y : V n r, Adj x y → x ≠ y) ∧ (∀ x y : V n r, Adj x y → Adj y x) ∧
    (∀ x y : V n r, Relation.ReflTransGen Adj x y) ∧
    size (demand n r) = 2 ∧ supportSize (demand n r) = 2 ∧
    pebblingNumber n r 2 ≤ cap n r ∧ cap n r < 12 * pile n + 1 ∧
    12 * pile n + 1 ≤ targetNumber (demand n r) ∧
    targetNumber (demand n r) ≤ arbitraryNumber n r 2 :=
  ⟨graph_order n r, diameter n r, fun _ _ e => e.ne, fun _ _ e => e.symm, paths,
   size_demand n r, support_demand n r, two_upper n r,
   lt_of_le_of_lt (smaller n r) (separation n h), lower n r,
   (arbitrary_maximum n r 2).1 _ (size_demand n r)⟩

/-- All four formulations fail on each member of each family. -/
theorem four (n : ℕ) (r : Bool) (h : 13 ≤ n) :
    pebblingNumber n r 2 < arbitraryNumber n r 2 ∧
    (∀ v : V n r, targetNumber (stack 2 v) < targetNumber (demand n r)) ∧
    pebblingNumber n r 2 < targetNumber (demand n r) ∧
    pebblingNumber n r 2 + 1 < targetNumber (demand n r) + supportSize (demand n r) := by
  have strict := lt_of_le_of_lt ((two_upper n r).trans (smaller n r)) (separation n h)
  have f := lt_of_lt_of_le strict (lower n r)
  refine ⟨lt_of_lt_of_le f ((arbitrary_maximum n r 2).1 _ (size_demand n r)),
    fun v => lt_of_le_of_lt ((stack_maximum n r 2).1 v) f, f, ?_⟩
  rw [support_demand]
  omega

theorem exponential (n : ℕ) (r : Bool) (h : 15 ≤ n) :
    pebblingNumber n r 2 + 2^(n-2) ≤ targetNumber (demand n r) := by
  have e : 2^n / 4 = 2^(n-2) := by
    have eq : 2^n = 2^(n-2) * 4 := by
      change 2^n = 2^(n-2) * 2^2
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [eq, Nat.mul_div_cancel _ (by decide)]
  rw [← e]
  exact (Nat.add_le_add_right ((two_upper n r).trans (smaller n r)) _).trans
    ((gap_at n h).trans (lower n r))

theorem ratio (r : Bool) (a b : ℕ) (h : 23 * a < 24 * b) :
    ∃ N, ∀ n ≥ N, a * pebblingNumber n r 2 < b * targetNumber (demand n r) := by
  obtain ⟨N,hN⟩ := eventual a b h
  exact ⟨N, fun n hn => lt_of_le_of_lt
    (Nat.mul_le_mul_left a ((two_upper n r).trans (smaller n r)))
    (lt_of_lt_of_le (hN n hn) (Nat.mul_le_mul_left b (lower n r)))⟩

theorem small :
    Fintype.card (V 13 true) = 518 ∧ Diameter 13 true 15 ∧
    pebblingNumber 13 true 2 ≤ 67087 ∧ 67087 < 68377 ∧
    68377 ≤ targetNumber (demand 13 true) :=
  ⟨graph_order 13 true, diameter 13 true, two_upper 13 true, by decide, lower 13 true⟩

theorem full14 :
    Fintype.card (V 13 false) = 854 ∧ Diameter 13 false 15 ∧
    pebblingNumber 13 false 2 ≤ 68095 ∧ 68095 < 68377 ∧
    68377 ≤ targetNumber (demand 13 false) :=
  ⟨graph_order 13 false, diameter 13 false, two_upper 13 false, by decide, lower 13 false⟩

theorem sharpened :
    pebblingNumber 14 false 2 ≤ 133811 ∧ 133811 < 136771 ∧
    136771 ≤ targetNumber (demand 14 false) := by
  refine ⟨two_upper 14 false, by decide, ?_⟩
  obtain ⟨C,h,f⟩ := sharper
  by_contra! h'
  exact f (target_spec _ C (by omega))
end FP
