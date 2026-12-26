import Balance
import Split

namespace TP

private def eligible (b : Bool) (p : Choice) : V → Prop
  | .inl s => fits b p s
  | .inr _ => True

private instance eligible_dec (b : Bool) (p : Choice) : DecidablePred (eligible b p)
  | .inl s => inferInstanceAs (Decidable (fits b p s))
  | .inr _ => isTrue trivial

/-- Only sources impose a constraint on the chosen label. The two
    complementary labels from balance therefore split the whole board. -/
theorem split_target (b : Bool) (C : Board) (h : 134400 ≤ size C) :
    ∃ p q : Choice, ∃ A B : Board, A+B ≤ C ∧ 67200 ≤ size A ∧ 67200 ≤ size B ∧
      (∀ s, ¬ fits b p s → A (src s) = 0) ∧ (∀ s, ¬ fits b q s → B (src s) = 0) := by
  obtain ⟨p,q,hpq,hp,hq⟩ := balance b (fun s => C (src s))
  have cov (x : V) : eligible b p x ∨ eligible b q x := by
    cases x with
    | inl s => exact hpq s
    | inr _ => exact .inl trivial
  have lift (r : Choice) (hr : 2 * (∑ s, if fits b r s then 0 else C (src s)) ≤
      ∑ s, C (src s)) :
      2 * (∑ x, if eligible b r x then 0 else C x) ≤ size C := by
    unfold size
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type C]
    have clear : (∑ x : ((Fin 15 × L) ⊕ Bool),
        if eligible b r (.inr x) then 0 else C (.inr x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      exact ite_eq_left (show eligible b r (.inr x) from trivial)
    rw [clear, Nat.add_zero]
    exact hr.trans (Nat.le_add_right _ _)
  obtain ⟨A,B,hAB,hA,hB,sa,sb⟩ := splitBoard C _ _ cov h (lift p hp) (lift q hq)
  refine ⟨p,q,A,B,hAB,hA,hB,?_,?_⟩
  · intro s hs
    exact Nat.eq_zero_of_not_pos fun hpos => hs (sa (src s) hpos)
  · intro s hs
    exact Nat.eq_zero_of_not_pos fun hpos => hs (sb (src s) hpos)

end TP
#print axioms TP.split_target
