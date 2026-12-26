import Road

namespace TP

private def height : V → Fin 15
  | .inl _ => 0
  | .inr (.inl (i,_)) => i
  | .inr (.inr _) => 14

private theorem hopAcross (i : Fin 15) (l m : L) : Hop (site i l) (site i m) := by
  by_cases e : l = m
  · subst l; exact Hop.refl _
  · exact .inr (.side _ _ _ e)

private theorem landHeight (l : L) (v : V) :
    Can (packets 4 (token v)) (site (height v) l) := by
  rcases v with s | ⟨i,m⟩ | b
  · exact Hop.four (.inr (.start s (.inr s) rfl)) (hopAcross 0 _ l)
  · exact Hop.four (Hop.refl _) (hopAcross i m l)
  · let m : L := .inr (0,false,false)
    exact Hop.four (.inr (.back m b trivial)) (hopAcross 14 m l)

private theorem fromBelow (j : Fin 15) (l : L) (A : Board) (h : 2^j.val ≤ size A)
    (eligible : ∀ v, 0 < A v → height v ≤ j) :
    Can (packets 4 A) (site j l) := by
  let f : ℕ → Fin 15 := fun t => ⟨j.val-t,by omega⟩
  have stop : f 0 = j := by ext; simp [f]
  rw [← stop]
  apply road j.val 4 A (fun t => site (f t) l) _ h
  · intro v pos
    have := eligible v pos
    refine ⟨j.val - (height v).val, by omega, ?_⟩
    have e : f (j.val - (height v).val) = height v := by
      ext
      simp only [f]
      omega
    rw [e]
    exact landHeight l v
  · intro i hi
    apply Adj.up
    simp only [f]
    omega

private theorem fromAbove (j : Fin 15) (l : L) (A : Board) (h : 2^(14-j.val) ≤ size A)
    (eligible : ∀ v, 0 < A v → j ≤ height v) :
    Can (packets 4 A) (site j l) := by
  let f : ℕ → Fin 15 := fun t => ⟨min 14 (j.val+t),by omega⟩
  have stop : f 0 = j := by ext; simp only [f]; omega
  rw [← stop]
  apply road (14-j.val) 4 A (fun t => site (f t) l) _ h
  · intro v pos
    have := eligible v pos
    refine ⟨(height v).val - j.val, by omega, ?_⟩
    have e : f ((height v).val - j.val) = height v := by
      ext
      simp only [f]
      omega
    rw [e]
    exact landHeight l v
  · intro i hi
    apply Adj.down
    simp only [f]
    omega

/-- At least one of the two arms has enough packets for its own length.
    Packets at the target height are available to either arm. -/
theorem site_one (j : Fin 15) (l : L) (F : Board) (h : 2^14 ≤ size F) :
    Can (packets 4 F) (site j l) := by
  let A : Board := fun v => if height v ≤ j then F v else 0
  let B : Board := fun v => if j ≤ height v then F v else 0
  have enough : size F ≤ size A + size B := by
    rw [← size_add]
    apply Finset.sum_le_sum
    intro v _
    simp only [Pi.add_apply, A, B]
    split <;> split <;> omega
  have cap : 2^j.val + 2^(14 - j.val) ≤ 2^14 + 1 := by
    exact (by decide : ∀ i : Fin 15, 2^i.val + 2^(14 - i.val) ≤ (2:ℕ)^14 + 1) j
  by_cases ha : 2^j.val ≤ size A
  · have le : A ≤ F := by intro v; simp [A]; split <;> omega
    have eligible (v : V) (pos : 0 < A v) : height v ≤ j := by
      by_contra hn
      simp [A,hn] at pos
    exact (fromBelow j l A ha eligible).mono (packets_le _ le)
  · have le : B ≤ F := by intro v; simp [B]; split <;> omega
    have eligible (v : V) (pos : 0 < B v) : j ≤ height v := by
      by_contra hn
      simp [B,hn] at pos
    exact (fromAbove j l B (by omega) eligible).mono (packets_le _ le)

end TP
