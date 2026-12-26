import FMain
import GLimit

/-! The grid construction, the numerical witness and the asymptotic separation.
The earlier proofs are available in the namespaces TP and FP. -/
namespace GP

theorem grid_bounds (n : ℕ) (h : 8 ≤ n) :
    pebblingNumber n 2 ≤ 2^((n+1)+2) + 9*(n+1) + 30 ∧
    2^((n+1)+2) + 9*(n+1) + 30 < 9*((2^((n+1)+3)-1)/17) + 1 ∧
    9*((2^((n+1)+3)-1)/17) + 1 ≤ targetNumber (demand n) := by
  have a : 2^((n+1)+2) = 8*2^n := by rw [pow_add]; ring
  have b : 2^((n+1)+3) = 16*2^n := by rw [pow_add]; ring
  rw [a,b]
  exact ⟨two_upper n, separation n h, lower n⟩

/-- An explicit finite statement directly in legal-move semantics. -/
theorem witness :
    Fintype.card (V 8) = 92 ∧ (∑ x : V 8, degree x) = 2*493 ∧ Diameter 8 10 ∧
    (∀ x y : V 8, Adj x y → x ≠ y) ∧ (∀ x y : V 8, Adj x y → Adj y x) ∧
    (∀ x y : V 8, Relation.ReflTransGen Adj x y) ∧
    (∀ C : Board 8, 2159 ≤ size C → ∀ v, Solves C (stack 2 v)) ∧
    (∀ s : S, losing (src s) = 240) ∧ size losing = 2160 ∧
    ¬ Solves losing (token (goal false) + token (goal true)) := by
  refine ⟨graph_order 8, edge_count_8, diameter 8, fun _ _ e => e.ne, fun _ _ e => e.symm,
    paths, ?_, fun _ => rfl, losing_board.1, losing_board.2⟩
  intro C h v
  rw [stack_two]
  exact upper C h v

theorem verified :
    (pebblingNumber 8 2 ≤ 2159 ∧ 2159 < 2161 ∧ 2161 ≤ targetNumber (demand 8)) ∧
    (∀ n, 8 ≤ n →
      pebblingNumber n 2 < arbitraryNumber n 2 ∧
      (∀ v : V n, targetNumber (stack 2 v) < targetNumber (demand n)) ∧
      pebblingNumber n 2 < targetNumber (demand n) ∧
      pebblingNumber n 2 + 1 < targetNumber (demand n) + supportSize (demand n)) ∧
    (∀ n, 9 ≤ n → pebblingNumber n 2 + 2^(n-3) ≤ targetNumber (demand n)) ∧
    ((18 : ℝ) / 17 ≤ Filter.liminf (fun n =>
      (targetNumber (demand n) : ℝ) / pebblingNumber n 2) Filter.atTop) ∧
    ((18 : ℝ) / 17 ≤ Filter.liminf (fun n =>
      (arbitraryNumber n 2 : ℝ) / pebblingNumber n 2) Filter.atTop) :=
  ⟨⟨two_upper 8, by decide, lower 8⟩, four, exponential, limit_ratio, arbitrary_ratio⟩

end GP
#print axioms GP.witness
#print axioms GP.verified

