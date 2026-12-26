import FLegal
namespace FP
variable {n : ℕ} {r : Bool}



private theorem takingOn (C : Board n r) (s : Finset (V n r)) (num : ℕ) (h : num ≤ ∑ v ∈ s, C v) :
    ∃ A : Board n r, A ≤ C ∧ (∑ v ∈ s, A v) = num := by
  classical
  induction s using Finset.induction_on generalizing num with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact ⟨C, le_rfl, by rw [Finset.sum_empty]; omega⟩
  | @insert v s hv ih =>
    rw [Finset.sum_insert hv] at h
    obtain ⟨A,ha,hs⟩ := ih (num - C v) (by omega)
    let B : Board n r := fun z => if z = v then min num (C v) else A z
    refine ⟨B, ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z
        exact (show B v = min num (C v) by simp [B]).le.trans (min_le_right _ _)
      · simpa [B,hz] using ha z
    · have eq : (∑ z ∈ s, B z) = ∑ z ∈ s, A z := by
        apply Finset.sum_congr rfl
        intro z hz
        have hne : z ≠ v := fun e => hv (e ▸ hz)
        simp [B,hne]
      rw [Finset.sum_insert hv,eq,hs,show B v = min num (C v) by simp [B]]
      omega

theorem taking (C : Board n r) (num : ℕ) (h : num ≤ size C) :
    ∃ A : Board n r, A ≤ C ∧ size A = num :=
  takingOn C Finset.univ num h

theorem size_add (A B : Board n r) : size (A+B) = size A + size B := by
  simp only [size, Pi.add_apply, Finset.sum_add_distrib]

/-- Assign the forced piles first. Split the remaining pebbles, which are eligible
    for either side, to bring each side to at least half the required threshold. -/
theorem splitBoard (C : Board n r) (P Q : V n r → Prop) [DecidablePred P] [DecidablePred Q]
    (both : ∀ v, P v ∨ Q v) (total : 2 * half n r ≤ size C)
    (hP : 2 * (∑ v, if P v then 0 else C v) ≤ size C)
    (hQ : 2 * (∑ v, if Q v then 0 else C v) ≤ size C) :
    ∃ A B : Board n r, A + B ≤ C ∧ half n r ≤ size A ∧ half n r ≤ size B ∧
      (∀ v, 0 < A v → P v) ∧ (∀ v, 0 < B v → Q v) := by
  let L : Board n r := fun v => if Q v then 0 else C v
  let R : Board n r := fun v => if P v then 0 else C v
  let E : Board n r := fun v => if P v ∧ Q v then C v else 0
  have eq : L + R + E = C := by
    funext v
    rcases both v with hp|hq
    · by_cases hq : Q v <;> simp [L,R,E,hp,hq]
    · by_cases hp : P v <;> simp [L,R,E,hp,hq]
  have mass := congrArg size eq
  rw [size_add, size_add] at mass
  change 2 * size R ≤ size C at hP
  change 2 * size L ≤ size C at hQ
  obtain ⟨J,hj,sj⟩ := taking E (half n r - size L) (by omega)
  let K : Board n r := fun v => E v - J v
  have jk : J + K = E := by
    funext v
    exact Nat.add_sub_of_le (hj v)
  have ss := congrArg size jk
  rw [size_add] at ss
  refine ⟨L + J, R + K, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_add_add_comm, jk, eq]
  · rw [size_add]
    omega
  · rw [size_add]
    omega
  · intro v hv
    by_contra hn
    have hq := (both v).resolve_left hn
    have hz := hj v
    simp [L,E,hn,hq] at hv hz
    omega
  · intro v hv
    by_contra hn
    have hp := (both v).resolve_right hn
    simp [R,K,E,hn,hp] at hv



private def eligible (b : Bool) (p : Choice) : V n r → Prop
  | .inl s => fits b p s
  | .inr _ => True

private instance eligible_dec (b : Bool) (p : Choice) : DecidablePred (eligible (n := n) (r := r) b p)
  | .inl s => inferInstanceAs (Decidable (fits b p s))
  | .inr _ => isTrue trivial

/-- Only sources impose a constraint on the chosen label. The two
    complementary labels from balance therefore split the whole board. -/
theorem split_target (b : Bool) (C : Board n r) (h : cap n r ≤ size C) :
    ∃ p q : Choice, ∃ A B : Board n r, A+B ≤ C ∧ half n r ≤ size A ∧ half n r ≤ size B ∧
      (∀ s, ¬ fits b p s → A (src s) = 0) ∧ (∀ s, ¬ fits b q s → B (src s) = 0) := by
  obtain ⟨p,q,hpq,hp,hq⟩ := TP.balance b (fun s => C (src s))
  have cov (x : V n r) : eligible b p x ∨ eligible b q x := by
    cases x with
    | inl s => exact hpq s
    | inr _ => exact .inl trivial
  have lift (w : Choice) (hr : 2 * (∑ s, if fits b w s then 0 else C (src s)) ≤
      ∑ s, C (src s)) :
      2 * (∑ x, if eligible b w x then 0 else C x) ≤ size C := by
    unfold size
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type C]
    have clear : (∑ x : ((Fin (n+1) × L r) ⊕ Bool),
        if eligible (r := r) b w (.inr x) then 0 else C (.inr x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      exact ite_eq_left (show eligible (r := r) b w (.inr x) from trivial)
    rw [clear, Nat.add_zero]
    exact hr.trans (Nat.le_add_right _ _)
  have hh : 2 * half n r ≤ size C := by
    have ho : 14 ≤ order n r := Nat.le_add_left _ _
    unfold cap at h
    unfold half
    omega
  obtain ⟨A,B,hAB,hA,hB,sa,sb⟩ := splitBoard C _ _ cov hh (lift p hp) (lift q hq)
  refine ⟨p,q,A,B,hAB,hA,hB,?_,?_⟩
  · intro s hs
    exact Nat.eq_zero_of_not_pos fun hpos => hs (sa (src s) hpos)
  · intro s hs
    exact Nat.eq_zero_of_not_pos fun hpos => hs (sb (src s) hpos)

end FP
