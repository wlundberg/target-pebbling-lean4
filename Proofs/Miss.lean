import CoreGraph
namespace TP

private theorem extendChoice {l : L} {b : Bool} (h : endsAt l b) :
    ∃ p : Choice, ∀ s, covers l s → fits b p s := by
  rcases l with ⟨a,p⟩ | t
  · change a = b at h
    subst a
    exact ⟨p,fun _ e => e⟩
  · exact ⟨(t.1,fun _ => false),fun s e => Or.inl (congrArg Prod.fst (show s = t from e))⟩

theorem miss {l m : L} (a : endsAt l false) (b : endsAt m true) :
    ∃ s, ¬ covers l s ∧ ¬ covers m s := by
  obtain ⟨p,hp⟩ := extendChoice a
  obtain ⟨q,hq⟩ := extendChoice b
  have third (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert i j
    decide
  obtain ⟨k,hi,hj⟩ := third p.1 q.1
  refine ⟨(k,!(p.2 k),!(q.2 k)),fun e => ?_,fun e => ?_⟩
  · have h := hp _ e
    simp [fits, hi] at h
  · have h := hq _ e
    simp [fits, hj] at h

end TP
