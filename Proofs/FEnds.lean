import FRoad

namespace FP

variable {n : ℕ} {r : Bool}

private theorem hop_side (i : Fin (n+1)) (l m : L r) : Hop (site i l) (site i m) := by
  by_cases e : l = m
  · subst l; exact Hop.refl _
  · exact .inr (.side i l m e)

/-- Count the path from a source to the top of its private column. -/
private def bottomLine (s : S) : ℕ → V n r
  | 0 => src s
  | i+1 => site ⟨min i n,by omega⟩ (.inr s)

private theorem bottom_path (s : S) (i : ℕ) (hi : i < n+1) :
    Adj (bottomLine (n:=n) (r:=r) s (i+1)) (bottomLine s i) := by
  cases i with
  | zero => exact Adj.ret s (.inr s) rfl
  | succ i =>
    unfold bottomLine
    apply Adj.down
    simp only
    omega

private theorem bottom_land (s : S) (v : V n r) :
    ∃ j ≤ n+1, Hop v (bottomLine s j) := by
  rcases v with t | (⟨i,l⟩ | b)
  · refine ⟨0,by omega,?_⟩
    by_cases h : t = s
    · subst t; exact Hop.refl _
    · exact .inr (.bottom t s h)
  · refine ⟨i.val + 1, by omega, ?_⟩
    have e : bottomLine (n:=n) (r:=r) s (i.val+1) = site i (.inr s) := by
      exact congrArg (fun j => site j (.inr s)) (show (⟨min i.val n,by omega⟩ : Fin (n+1)) = i by apply Fin.ext; simp only; omega)
    rw [e]
    exact hop_side i l _
  · refine ⟨n+1,le_rfl,?_⟩
    have last : bottomLine (n:=n) (r:=r) s (n+1) = site (Fin.last n) (.inr s) := by
      simp [bottomLine, Fin.last]
    rw [last]
    exact .inr (.back (.inr s) b trivial)

theorem bottom_one (s : S) (C : Board n r) (h : half n r ≤ size C) : Can C (src s) := by
  obtain ⟨F,le,hF⟩ := two_packets h
  refine Can.mono (road (n+1) 2 F (bottomLine s) (bottom_path s) hF ?_) le
  intro v _
  obtain ⟨j,hj,hv⟩ := bottom_land s v
  exact ⟨j,hj,hv.pair⟩

/-- Count a line backwards from an upper terminal. -/
private def topLine (b : Bool) (p : Choice) : ℕ → V n r
  | 0 => goal b
  | i+1 => site ⟨n-i,by omega⟩ (label r b p)

private theorem top_path (b : Bool) (p : Choice) (i : ℕ) (hi : i < n+1) :
    Adj (topLine (n:=n) (r:=r) b p (i+1)) (topLine b p i) := by
  cases i with
  | zero => exact .finish (label r b p) b (label_ends r b p)
  | succ i =>
    unfold topLine
    apply Adj.up
    simp only
    omega

private theorem top_land (b : Bool) (p : Choice) (v : V n r)
    (ok : ∀ s, v = src s → fits b p s) : ∃ j ≤ n+1, Hop v (topLine b p j) := by
  rcases v with s | (⟨i,l⟩ | c)
  · refine ⟨n+1,le_rfl,?_⟩
    have first : topLine (n:=n) (r:=r) b p (n+1) = site 0 (label r b p) := by
      simp [topLine, Fin.zero_eta]
    rw [first]
    exact .inr (.start s (label r b p) ((label_covers r b p s).mpr (ok s rfl)))
  · refine ⟨(n-i.val)+1,by omega,?_⟩
    have e : topLine (n:=n) (r:=r) b p (n-i.val+1) = site i (label r b p) := by
      exact congrArg (fun j => site j (label r b p)) (show (⟨n-(n-i.val),by omega⟩ : Fin (n+1)) = i by apply Fin.ext; simp only; omega)
    rw [e]
    exact hop_side i l _
  · refine ⟨0,by omega,?_⟩
    by_cases h : c = b
    · subst c; exact Hop.refl _
    · exact .inr (.top c b h)

theorem top_one (b : Bool) (p : Choice) (C : Board n r) (h : half n r ≤ size C)
    (ok : ∀ s, ¬ fits b p s → C (src s) = 0) : Can C (goal b) := by
  obtain ⟨F,le,hF⟩ := two_packets h
  refine Can.mono (road (n+1) 2 F (topLine b p) (top_path b p) hF ?_) le
  intro v hv
  have good (s : S) (eq : v = src s) : fits b p s := by
    by_contra hn
    have e : 2 * F v ≤ C v := le v
    rw [eq,ok s hn] at e
    subst v
    omega
  obtain ⟨j,hj,a⟩ := top_land b p v good
  exact ⟨j,hj,a.pair⟩

theorem top_two (C : Board n r) (h : cap n r ≤ size C) (b : Bool) :
    Solves C (token (goal b) + token (goal b)) := by
  obtain ⟨p,q,A,B,le,hA,hB,sa,sb⟩ := split_target b C h
  exact solves_pair.mpr ⟨A,B,le,top_one b p A hA sa,top_one b q B hB sb⟩

theorem bottom_two (C : Board n r) (h : cap n r ≤ size C) (s : S) :
    Solves C (token (src s) + token (src s)) := by
  have enough : 2 * half n r ≤ size C := by
    have h₀ : 1 ≤ order n r := by unfold order; omega
    unfold cap at h
    unfold half
    omega
  obtain ⟨A,B,e,ha,hb⟩ := packet_split C (half n r) enough
  exact solves_pair.mpr ⟨A,B,e.le,bottom_one s A ha,bottom_one s B hb⟩
end FP
