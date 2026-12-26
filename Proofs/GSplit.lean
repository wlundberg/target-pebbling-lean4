import GLegal
namespace GP
variable {n : ℕ}



private theorem takingOn (C : Board n) (s : Finset (V n)) (num : ℕ) (h : num ≤ ∑ v ∈ s, C v) :
    ∃ A : Board n, A ≤ C ∧ (∑ v ∈ s, A v) = num := by
  classical
  induction s using Finset.induction_on generalizing num with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact ⟨C, le_rfl, by rw [Finset.sum_empty]; omega⟩
  | @insert v s hv ih =>
    rw [Finset.sum_insert hv] at h
    obtain ⟨A,ha,hs⟩ := ih (num - C v) (by omega)
    let B : Board n := fun z => if z = v then min num (C v) else A z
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

theorem taking (C : Board n) (num : ℕ) (h : num ≤ size C) :
    ∃ A : Board n, A ≤ C ∧ size A = num :=
  takingOn C Finset.univ num h

theorem size_add (A B : Board n) : size (A+B) = size A + size B := by
  simp only [size, Pi.add_apply, Finset.sum_add_distrib]

/-- Assign the forced piles first. Split the remaining pebbles, which are eligible
    for either side, to bring each side to at least half the required threshold. -/
theorem splitBoard (C : Board n) (P Q : V n → Prop) [DecidablePred P] [DecidablePred Q]
    (both : ∀ v, P v ∨ Q v) (total : 2 * 2^(n+1) ≤ size C)
    (hP : 2 * (∑ v, if P v then 0 else C v) ≤ size C)
    (hQ : 2 * (∑ v, if Q v then 0 else C v) ≤ size C) :
    ∃ A B : Board n, A + B ≤ C ∧ 2^(n+1) ≤ size A ∧ 2^(n+1) ≤ size B ∧
      (∀ v, 0 < A v → P v) ∧ (∀ v, 0 < B v → Q v) := by
  let L : Board n := fun v => if Q v then 0 else C v
  let R : Board n := fun v => if P v then 0 else C v
  let E : Board n := fun v => if P v ∧ Q v then C v else 0
  have eq : L + R + E = C := by
    funext v
    rcases both v with hp|hq
    · by_cases hq : Q v <;> simp [L,R,E,hp,hq]
    · by_cases hp : P v <;> simp [L,R,E,hp,hq]
  have mass := congrArg size eq
  rw [size_add, size_add] at mass
  change 2 * size R ≤ size C at hP
  change 2 * size L ≤ size C at hQ
  obtain ⟨J,hj,sj⟩ := taking E (2^(n+1) - size L) (by omega)
  let K : Board n := fun v => E v - J v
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



/-- Every non-source can use any lane. A source must use a label
    that does not omit its row (for X) or column (for Y). -/
private def eligible (b : Bool) (p : Fin 3) : V n → Prop
  | .inl s => fits b p s
  | .inr _ => True

private theorem covers_pair (b : Bool) (i j : Fin 3) (hne : i ≠ j) (v : V n) :
    eligible b i v ∨ eligible b j v := by
  cases v with
  | inr _ => exact .inl trivial
  | inl s =>
    change fits b i s ∨ fits b j s
    cases b <;> simp [fits] <;> omega

/-- Among three pairwise disjoint omitted groups at least two have
    at most half the packet mass. Split the flexible packets last. -/
theorem split_target (b : Bool) (C : Board n) (h : 2*2^(n+1) ≤ size C) :
    ∃ p q : Fin 3, ∃ A B : Board n, A+B ≤ C ∧ 2^(n+1) ≤ size A ∧ 2^(n+1) ≤ size B ∧
      (∀ s, ¬ fits b p s → A (src s) = 0) ∧ (∀ s, ¬ fits b q s → B (src s) = 0) := by
  classical
  let missed (i : Fin 3) : Board n := fun v => if eligible b i v then 0 else C v
  have bound (i j : Fin 3) (hne : i ≠ j) : size (missed i) + size (missed j) ≤ size C := by
    rw [← size_add]
    apply Finset.sum_le_sum
    intro v _
    rcases covers_pair b i j hne v with hi|hj
    · simp [missed, hi]; split <;> omega
    · simp [missed, hj]; split <;> omega
  have choose : ∃ i j : Fin 3, i ≠ j ∧ 2 * size (missed i) ≤ size C ∧
      2 * size (missed j) ≤ size C := by
    have h01 := bound 0 1 (by decide)
    have h02 := bound 0 2 (by decide)
    have h12 := bound 1 2 (by decide)
    by_cases h0 : 2 * size (missed 0) ≤ size C
    · by_cases h1 : 2 * size (missed 1) ≤ size C
      · exact ⟨0,1,by decide,h0,h1⟩
      · exact ⟨0,2,by decide,h0,by omega⟩
    · exact ⟨1,2,by decide,by omega,by omega⟩
  obtain ⟨i,j,hij,hi,hj⟩ := choose
  obtain ⟨A,B,hAB,hA,hB,sa,sb⟩ :=
    splitBoard C _ _ (covers_pair b i j hij) h hi hj
  refine ⟨i,j,A,B,hAB,hA,hB,?_,?_⟩
  · intro s hs
    exact Nat.eq_zero_of_not_pos fun hpos => hs (sa (src s) hpos)
  · intro s hs
    exact Nat.eq_zero_of_not_pos fun hpos => hs (sb (src s) hpos)
end GP
