import GRoad

namespace GP

variable {n : ℕ}

private def height : V n → Fin (n+1)
  | .inl _ => 0
  | .inr (.inl (i,_)) => i
  | .inr (.inr _) => Fin.last n

private theorem hopAcross (i : Fin (n+1)) (l m : L) : Hop (site i l) (site i m) := by
  by_cases e : l = m
  · subst l; exact Hop.refl _
  · exact .inr (.side _ _ _ e)

private theorem landHeight (l : L) (v : V n) :
    Can (packets laneCost (token v)) (site (height v) l) := by
  rcases v with s | ⟨i,m⟩ | b
  · rw [packets_token (k := laneCost) (v := src (n := n) s) (m := fun _ => 4) rfl]
    exact Hop.four (.inr (.start s (priv s) (priv_covers s))) (hopAcross 0 _ l)
  · rw [packets_token (k := laneCost) (v := site i m) (m := pairCost) rfl]
    exact (hopAcross i m l).pair
  · rw [packets_token (k := laneCost) (v := goal (n := n) b) (m := fun _ => 4) rfl]
    exact Hop.four (.inr (.back (priv (0,0)) b (priv_ends (0,0) b)))
      (hopAcross (Fin.last n) _ l)

private theorem fromBelow (j : Fin (n+1)) (l : L) (A : Board n) (h : 2^j.val ≤ size A)
    (eligible : ∀ v, 0 < A v → height v ≤ j) :
    Can (packets laneCost A) (site j l) := by
  let f : ℕ → Fin (n+1) := fun t => ⟨j.val-t,by omega⟩
  have stop : f 0 = j := by ext; simp [f]
  rw [← stop]
  apply road j.val laneCost A (fun t => site (f t) l) _ h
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

private theorem fromAbove (j : Fin (n+1)) (l : L) (A : Board n) (h : 2^(n-j.val) ≤ size A)
    (eligible : ∀ v, 0 < A v → j ≤ height v) :
    Can (packets laneCost A) (site j l) := by
  let f : ℕ → Fin (n+1) := fun t => ⟨min n (j.val+t),by omega⟩
  have stop : f 0 = j := by ext; simp only [f]; omega
  rw [← stop]
  apply road (n-j.val) laneCost A (fun t => site (f t) l) _ h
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
theorem site_one (j : Fin (n+1)) (l : L) (F : Board n) (h : 2^n ≤ size F) :
    Can (packets laneCost F) (site j l) := by
  let A : Board n := fun v => if height v ≤ j then F v else 0
  let B : Board n := fun v => if j ≤ height v then F v else 0
  have enough : size F ≤ size A + size B := by
    rw [← size_add]
    apply Finset.sum_le_sum
    intro v _
    simp only [Pi.add_apply, A, B]
    split <;> split <;> omega
  have arms : 2^j.val + 2^(n - j.val) ≤ (2:ℕ)^n + 1 := by
    have mul : 2^j.val * 2^(n - j.val) = (2:ℕ)^n := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : j.val ≤ n)]
    have lo : (1:ℕ) ≤ 2^j.val := Nat.one_le_two_pow
    have hi : (1:ℕ) ≤ 2^(n - j.val) := Nat.one_le_two_pow
    have major := Nat.mul_le_mul_right (2^(n - j.val)) lo
    rw [one_mul, mul] at major
    have hmul := Nat.mul_le_mul_right (2^j.val - 1) hi
    rw [one_mul, Nat.mul_sub, mul_one, mul_comm (2^(n - j.val)) (2^j.val), mul] at hmul
    omega
  by_cases ha : 2^j.val ≤ size A
  · have le : A ≤ F := by intro v; simp [A]; split <;> omega
    have eligible (v : V n) (pos : 0 < A v) : height v ≤ j := by
      by_contra hn
      simp [A,hn] at pos
    exact (fromBelow j l A ha eligible).mono (packets_le _ le)
  · have le : B ≤ F := by intro v; simp [B]; split <;> omega
    have eligible (v : V n) (pos : 0 < B v) : j ≤ height v := by
      by_contra hn
      simp [B,hn] at pos
    exact (fromAbove j l B (by omega) eligible).mono (packets_le _ le)

end GP
