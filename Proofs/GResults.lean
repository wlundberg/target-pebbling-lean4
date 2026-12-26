import GThreshold
import GDistance
import GDegree

/-! The grid construction is indexed by n = d - 1. -/
namespace GP

theorem lower (n : ℕ) : 9 * pile n + 1 ≤ targetNumber (demand n) := by
  obtain ⟨C,h,f⟩ := obstruction n
  by_contra! h'
  exact f (target_spec _ C (by omega))

theorem positive (n : ℕ) : 0 < pebblingNumber n 2 := by
  have := lower n
  have := split_le n
  have := twice n
  omega

theorem family (n : ℕ) (h : 8 ≤ n) :
    Fintype.card (V n) = 9*(n+1)+11 ∧ (∑ x : V n, degree x) = 2*(45*(n+1)+88) ∧
    Diameter n (n+2) ∧
    (∀ x y : V n, Adj x y → x ≠ y) ∧ (∀ x y : V n, Adj x y → Adj y x) ∧
    (∀ x y : V n, Relation.ReflTransGen Adj x y) ∧
    size (demand n) = 2 ∧ supportSize (demand n) = 2 ∧
    pebblingNumber n 2 ≤ cap n ∧ cap n < 9 * pile n + 1 ∧
    9 * pile n + 1 ≤ targetNumber (demand n) ∧
    targetNumber (demand n) ≤ arbitraryNumber n 2 :=
  ⟨graph_order n, edge_count n, diameter n, fun _ _ e => e.ne, fun _ _ e => e.symm, paths,
   size_demand n, support_demand n, two_upper n, separation n h, lower n, split_le n⟩

theorem four (n : ℕ) (h : 8 ≤ n) :
    pebblingNumber n 2 < arbitraryNumber n 2 ∧
    (∀ v : V n, targetNumber (stack 2 v) < targetNumber (demand n)) ∧
    pebblingNumber n 2 < targetNumber (demand n) ∧
    pebblingNumber n 2 + 1 < targetNumber (demand n) + supportSize (demand n) := by
  have f := lt_of_lt_of_le (lt_of_le_of_lt (two_upper n) (separation n h)) (lower n)
  refine ⟨lt_of_lt_of_le f (split_le n), fun v => lt_of_le_of_lt ((stack_maximum n 2).1 v) f, f, ?_⟩
  rw [support_demand]
  omega

theorem exponential (n : ℕ) (h : 9 ≤ n) :
    pebblingNumber n 2 + 2^(n-3) ≤ targetNumber (demand n) := by
  have large : 153 * n + 799 ≤ 5 * 2^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ]
      omega
  have eq : 2^n = 2^(n-3) * 8 := by
    change 2^n = 2^(n-3) * 2^3
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have up := two_upper n
  unfold cap at up
  have := floor_bound n
  have := lower n
  omega

theorem ratio (a b : ℕ) (h : 17 * a < 18 * b) :
    ∃ N, ∀ n ≥ N, a * pebblingNumber n 2 < b * targetNumber (demand n) := by
  obtain ⟨N,hN⟩ := eventual a b h
  exact ⟨N, fun n hn => lt_of_le_of_lt
    (Nat.mul_le_mul_left a (two_upper n))
    (lt_of_lt_of_le (hN n hn) (Nat.mul_le_mul_left b (lower n)))⟩

def losing : Board 8 := sourceBoard 8 (fun _ => 240)

theorem losing_board : size losing = 2160 ∧ ¬ Solves losing (demand 8) := by
  constructor
  · simp [losing,size,Fintype.sum_sum_type,sourceBoard,S]
  · apply source_obstruction
    intro s
    simp [S]

theorem small :
    Fintype.card (V 8) = 92 ∧ (∑ x : V 8, degree x) = 2*493 ∧ Diameter 8 10 ∧
    (∀ x y : V 8, Relation.ReflTransGen Adj x y) ∧
    size losing = 2160 ∧ ¬ Solves losing (demand 8) ∧
    pebblingNumber 8 2 ≤ 2159 ∧ 2159 < 2161 ∧
    2161 ≤ targetNumber (demand 8) ∧ targetNumber (demand 8) ≤ arbitraryNumber 8 2 :=
  ⟨graph_order 8, edge_count_8, diameter 8, paths, losing_board.1, losing_board.2,
    two_upper 8, by decide, lower 8, split_le 8⟩

end GP

