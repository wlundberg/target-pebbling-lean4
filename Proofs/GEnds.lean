import GRoad

namespace GP

variable {n : ℕ}

private theorem hop_side (i : Fin (n+1)) (l m : L) : Hop (site i l) (site i m) := by
  by_cases e : l = m
  · subst l; exact Hop.refl _
  · exact .inr (.side i l m e)

/-- Count the path from a source to the top of a common lane covering it. -/
private def bottomLine (s : S) : ℕ → V n
  | 0 => src s
  | i+1 => site ⟨min i n,by omega⟩ (priv s)

private theorem bottom_path (s : S) (i : ℕ) (hi : i < n+1) :
    Adj (bottomLine (n:=n) s (i+1)) (bottomLine s i) := by
  cases i with
  | zero => exact Adj.ret s (priv s) (priv_covers s)
  | succ i =>
    unfold bottomLine
    apply Adj.down
    simp only
    omega

private theorem bottom_land (s : S) (v : V n) :
    ∃ j ≤ n+1, Hop v (bottomLine s j) := by
  rcases v with t | (⟨i,l⟩ | b)
  · refine ⟨0,by omega,?_⟩
    by_cases h : t = s
    · subst t; exact Hop.refl _
    · exact .inr (.bottom t s h)
  · refine ⟨i.val + 1, by omega, ?_⟩
    have e : bottomLine (n:=n) s (i.val+1) = site i (priv s) := by
      exact congrArg (fun j => site j (priv s)) (show (⟨min i.val n,by omega⟩ : Fin (n+1)) = i by apply Fin.ext; simp only; omega)
    rw [e]
    exact hop_side i l _
  · refine ⟨n+1,le_rfl,?_⟩
    have last : bottomLine (n:=n) s (n+1) = site (Fin.last n) (priv s) := by
      simp [bottomLine, Fin.last]
    rw [last]
    exact .inr (.back (priv s) b (priv_ends s b))

theorem bottom_one (s : S) (F : Board n) (h : 2^(n+1) ≤ size F) :
    Can (packets pairCost F) (src s) := by
  refine road (n+1) pairCost F (bottomLine s) (bottom_path s) h ?_
  intro v _
  obtain ⟨j,hj,hv⟩ := bottom_land s v
  exact ⟨j,hj,hv.pair⟩

/-- Count a line backwards from an upper terminal. -/
private def topLine (b : Bool) (p : Fin 3) : ℕ → V n
  | 0 => goal b
  | i+1 => site ⟨n-i,by omega⟩ (label b p)

private theorem top_path (b : Bool) (p : Fin 3) (i : ℕ) (hi : i < n+1) :
    Adj (topLine (n:=n) b p (i+1)) (topLine b p i) := by
  cases i with
  | zero => exact .finish (label b p) b (label_ends b p)
  | succ i =>
    unfold topLine
    apply Adj.up
    simp only
    omega

private theorem top_land (b : Bool) (p : Fin 3) (v : V n)
    (ok : ∀ s, v = src s → fits b p s) : ∃ j ≤ n+1, Hop v (topLine b p j) := by
  rcases v with s | (⟨i,l⟩ | c)
  · refine ⟨n+1,le_rfl,?_⟩
    have first : topLine (n:=n) b p (n+1) = site 0 (label b p) := by
      simp [topLine, Fin.zero_eta]
    rw [first]
    exact .inr (.start s (label b p) ((label_covers b p s).mpr (ok s rfl)))
  · refine ⟨(n-i.val)+1,by omega,?_⟩
    have e : topLine (n:=n) b p (n-i.val+1) = site i (label b p) := by
      exact congrArg (fun j => site j (label b p)) (show (⟨n-(n-i.val),by omega⟩ : Fin (n+1)) = i by apply Fin.ext; simp only; omega)
    rw [e]
    exact hop_side i l _
  · refine ⟨0,by omega,?_⟩
    by_cases h : c = b
    · subst c; exact Hop.refl _
    · exact .inr (.top c b h)

theorem top_one (b : Bool) (p : Fin 3) (F : Board n) (h : 2^(n+1) ≤ size F)
    (ok : ∀ s, ¬ fits b p s → F (src s) = 0) : Can (packets pairCost F) (goal b) := by
  refine road (n+1) pairCost F (topLine b p) (top_path b p) h ?_
  intro v hv
  have good (s : S) (eq : v = src s) : fits b p s := by
    by_contra hn
    rw [eq,ok s hn] at hv
    omega
  obtain ⟨j,hj,a⟩ := top_land b p v good
  exact ⟨j,hj,a.pair⟩

theorem top_two (C : Board n) (h : cap n ≤ size C) (b : Bool) :
    Solves C (token (goal b) + token (goal b)) := by
  obtain ⟨F,le,hF⟩ := two_packets h
  obtain ⟨p,q,A,B,sub,hA,hB,sa,sb⟩ := split_target b F hF
  refine solves_pair.mpr ⟨_,_,?_,top_one b p A hA sa,top_one b q B hB sb⟩
  rw [packets_add]
  exact (packets_le pairCost sub).trans le

theorem bottom_two (C : Board n) (h : cap n ≤ size C) (s : S) :
    Solves C (token (src s) + token (src s)) := by
  obtain ⟨F,le,hF⟩ := two_packets h
  obtain ⟨A,B,e,ha,hb⟩ := packet_split F (2^(n+1)) hF
  refine solves_pair.mpr ⟨_,_,?_,bottom_one s A ha,bottom_one s B hb⟩
  rw [packets_add,e]
  exact le

end GP
