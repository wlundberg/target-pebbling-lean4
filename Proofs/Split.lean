import CoreGraph

namespace TP

def size (C : Board) := ∑ x, C x

private theorem takingOn (C : Board) (s : Finset V) (n : ℕ) (h : n ≤ ∑ v ∈ s, C v) :
    ∃ A : Board, A ≤ C ∧ (∑ v ∈ s, A v) = n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact ⟨C, le_rfl, by rw [Finset.sum_empty]; omega⟩
  | @insert v s hv ih =>
    rw [Finset.sum_insert hv] at h
    obtain ⟨A,ha,hs⟩ := ih (n - C v) (by omega)
    let B : Board := fun z => if z = v then min n (C v) else A z
    refine ⟨B, ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z
        exact (show B v = min n (C v) by simp [B]).le.trans (min_le_right _ _)
      · simpa [B,hz] using ha z
    · have eq : (∑ z ∈ s, B z) = ∑ z ∈ s, A z := by
        apply Finset.sum_congr rfl
        intro z hz
        have hne : z ≠ v := fun e => hv (e ▸ hz)
        simp [B,hne]
      rw [Finset.sum_insert hv,eq,hs,show B v = min n (C v) by simp [B]]
      omega

theorem taking (C : Board) (n : ℕ) (h : n ≤ size C) :
    ∃ A : Board, A ≤ C ∧ size A = n :=
  takingOn C Finset.univ n h

theorem size_add (A B : Board) : size (A+B) = size A + size B := by
  simp only [size, Pi.add_apply, Finset.sum_add_distrib]

/-- Assign the forced piles first. Split the remaining pebbles, which are eligible
    for either side, to bring each side to at least half the required threshold. -/
theorem splitBoard (C : Board) (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (both : ∀ v, P v ∨ Q v) (total : 134400 ≤ size C)
    (hP : 2 * (∑ v, if P v then 0 else C v) ≤ size C)
    (hQ : 2 * (∑ v, if Q v then 0 else C v) ≤ size C) :
    ∃ A B : Board, A + B ≤ C ∧ 67200 ≤ size A ∧ 67200 ≤ size B ∧
      (∀ v, 0 < A v → P v) ∧ (∀ v, 0 < B v → Q v) := by
  let L : Board := fun v => if Q v then 0 else C v
  let R : Board := fun v => if P v then 0 else C v
  let E : Board := fun v => if P v ∧ Q v then C v else 0
  have eq : L + R + E = C := by
    funext v
    rcases both v with hp|hq
    · by_cases hq : Q v <;> simp [L,R,E,hp,hq]
    · by_cases hp : P v <;> simp [L,R,E,hp,hq]
  have mass := congrArg size eq
  rw [size_add, size_add] at mass
  change 2 * size R ≤ size C at hP
  change 2 * size L ≤ size C at hQ
  obtain ⟨J,hj,sj⟩ := taking E (67200 - size L) (by omega)
  let K : Board := fun v => E v - J v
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

end TP
