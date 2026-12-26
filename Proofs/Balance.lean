import CoreGraph
import Mathlib.Algebra.BigOperators.Fin

namespace TP

private def row (b : Bool) (f : S → ℕ) (i : Fin 3) (a : Bool) : ℕ :=
  ∑ z : Bool, f (i, if b then (z,a) else (a,z))

private theorem sum_rows (b : Bool) (f : S → ℕ) :
    (∑ s, f s) = ∑ i, (row b f i true + row b f i false) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  cases b <;> simp [Fintype.sum_prod_type, row]
  omega

private theorem sum_missed (b : Bool) (f : S → ℕ) (p : Choice) :
    (∑ s, if fits b p s then 0 else f s) =
      ∑ i, if i = p.1 then 0 else row b f i (!p.2 i) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = p.1
  · simp [fits, h]
  · cases b <;> cases a : p.2 i <;>
      simp [Fintype.sum_prod_type, row, fits, h, a]

private theorem split_rows (r u : Bool → ℕ) (m : ℕ)
    (hr : r true + r false ≤ m) (hu : u true + u false ≤ m) :
    ∃ a : Bool, 2 * (r true + u a) ≤ m + (r true + r false) + (u true + u false) ∧
        2 * (r false + u (!a)) ≤ m + (r true + r false) + (u true + u false) := by
  by_cases h : 2 * (r true + u true) ≤ m + (r true + r false) + (u true + u false) ∧
                2 * (r false + u false) ≤ m + (r true + r false) + (u true + u false)
  · exact ⟨true,h⟩
  · refine ⟨false, ?_⟩
    change 2 * (r true + u false) ≤ _ ∧ 2 * (r false + u true) ≤ _
    omega

/-- Leave a heaviest block free in both labels. Choose opposite rows (or columns)
    in the other two blocks, balancing the piles that can use only one label. -/
theorem balance (b : Bool) (f : S → ℕ) :
    ∃ p q : Choice, (∀ s, fits b p s ∨ fits b q s) ∧
      2 * (∑ s : S, if fits b p s then 0 else f s) ≤ (∑ s : S, f s) ∧
      2 * (∑ s : S, if fits b q s then 0 else f s) ≤ (∑ s : S, f s) := by
  let m := fun i => row b f i true + row b f i false
  have pick : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ m j ≤ m i ∧ m k ≤ m i ∧
      ∀ g : Fin 3 → ℕ, (∑ t, g t) = g i + g j + g k := by
    by_cases h : m 1 ≤ m 0 ∧ m 2 ≤ m 0
    · exact ⟨0,1,2,by decide,by decide,by decide,h.1,h.2,Fin.sum_univ_three⟩
    by_cases h' : m 0 ≤ m 1 ∧ m 2 ≤ m 1
    · refine ⟨1,0,2,by decide,by decide,by decide,h'.1,h'.2,?_⟩
      intro g
      rw [Fin.sum_univ_three]
      omega
    · refine ⟨2,0,1,by decide,by decide,by decide,by omega,by omega,?_⟩
      intro g
      rw [Fin.sum_univ_three]
      omega
  obtain ⟨i,j,k,hij,hik,hjk,hj,hk,reorder⟩ := pick
  obtain ⟨a,ha,ha'⟩ := split_rows (row b f j) (row b f k) (m i) hj hk
  let u := fun t => if t = j then false else !a
  refine ⟨(i,u), (i,fun t => !(u t)), ?_, ?_, ?_⟩
  · intro s
    unfold fits
    generalize (if b then s.2.2 else s.2.1) = v
    change (s.1 = i ∨ v = u s.1) ∨ (s.1 = i ∨ v = !(u s.1))
    cases v <;> cases u s.1 <;> simp
  · rw [sum_missed, reorder, sum_rows, reorder]
    simpa [u,hij.symm,hik.symm,hjk.symm,m] using ha
  · rw [sum_missed, reorder, sum_rows, reorder]
    simpa [u,hij.symm,hik.symm,hjk.symm,m] using ha'

end TP
