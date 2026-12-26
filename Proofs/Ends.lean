import Road
import SplitTarget

namespace TP

private theorem hop_side (i : Fin 15) (l m : L) : Hop (site i l) (site i m) := by
  by_cases e : l = m
  · subst l; exact Hop.refl _
  · exact .inr (.side i l m e)

/-- Count the path from a source to the top of its private column. -/
private def bottomLine (s : S) : ℕ → V
  | 0 => src s
  | i+1 => site ⟨min i 14,by omega⟩ (.inr s)

private theorem bottom_path (s : S) (i : ℕ) (hi : i < 15) :
    Adj (bottomLine s (i+1)) (bottomLine s i) := by
  cases i with
  | zero => exact Adj.ret s (.inr s) rfl
  | succ i =>
    unfold bottomLine
    apply Adj.down
    simp only
    omega

private theorem bottom_land (s : S) (v : V) :
    ∃ j ≤ 15, Hop v (bottomLine s j) := by
  rcases v with t | (⟨i,l⟩ | b)
  · refine ⟨0,by decide,?_⟩
    by_cases h : t = s
    · subst t; exact Hop.refl _
    · exact .inr (.bottom t s h)
  · refine ⟨i.val + 1, by omega, ?_⟩
    have e : bottomLine s (i.val+1) = site i (.inr s) := by
      exact congrArg (fun j => site j (.inr s)) (show (⟨min i.val 14,by omega⟩ : Fin 15) = i by apply Fin.ext; simp only; omega)
    rw [e]
    exact hop_side i l _
  · exact ⟨15,le_rfl,.inr (.back (.inr s) b trivial)⟩

theorem bottom_one (s : S) (C : Board) (h : 67200 ≤ size C) : Can C (src s) := by
  obtain ⟨F,le,hF⟩ := two_packets h
  refine Can.mono (road 15 2 F (bottomLine s) (bottom_path s) hF ?_) le
  intro v _
  obtain ⟨j,hj,hv⟩ := bottom_land s v
  exact ⟨j,hj,hv.pair⟩

/-- Count a line backwards from an upper terminal. -/
private def topLine (b : Bool) (p : Choice) : ℕ → V
  | 0 => goal b
  | i+1 => site ⟨14-i,by omega⟩ (.inl (b,p))

private theorem top_path (b : Bool) (p : Choice) (i : ℕ) (hi : i < 15) :
    Adj (topLine b p (i+1)) (topLine b p i) := by
  cases i with
  | zero => exact .finish (.inl (b,p)) b rfl
  | succ i =>
    unfold topLine
    apply Adj.up
    simp only
    omega

private theorem top_land (b : Bool) (p : Choice) (v : V)
    (ok : ∀ s, v = src s → fits b p s) : ∃ j ≤ 15, Hop v (topLine b p j) := by
  rcases v with s | (⟨i,l⟩ | c)
  · exact ⟨15,le_rfl,.inr (.start s (.inl (b,p)) (ok s rfl))⟩
  · refine ⟨(14-i.val)+1,by omega,?_⟩
    have e : topLine b p (14-i.val+1) = site i (.inl (b,p)) := by
      exact congrArg (fun j => site j (.inl (b,p))) (show (⟨14-(14-i.val),by omega⟩ : Fin 15) = i by apply Fin.ext; simp only; omega)
    rw [e]
    exact hop_side i l _
  · refine ⟨0,by decide,?_⟩
    by_cases h : c = b
    · subst c; exact Hop.refl _
    · exact .inr (.top c b h)

theorem top_one (b : Bool) (p : Choice) (C : Board) (h : 67200 ≤ size C)
    (ok : ∀ s, ¬ fits b p s → C (src s) = 0) : Can C (goal b) := by
  obtain ⟨F,le,hF⟩ := two_packets h
  refine Can.mono (road 15 2 F (topLine b p) (top_path b p) hF ?_) le
  intro v hv
  have good (s : S) (eq : v = src s) : fits b p s := by
    by_contra hn
    have e : 2 * F v ≤ C v := le v
    rw [eq,ok s hn] at e
    subst v
    omega
  obtain ⟨j,hj,a⟩ := top_land b p v good
  exact ⟨j,hj,a.pair⟩

theorem top_two (C : Board) (h : 134400 ≤ size C) (b : Bool) :
    Solves C (token (goal b) + token (goal b)) := by
  obtain ⟨p,q,A,B,le,hA,hB,sa,sb⟩ := split_target b C h
  exact solves_pair.mpr ⟨A,B,le,top_one b p A hA sa,top_one b q B hB sb⟩

theorem bottom_two (C : Board) (h : 134400 ≤ size C) (s : S) :
    Solves C (token (src s) + token (src s)) := by
  obtain ⟨A,B,e,ha,hb⟩ := packet_split C 67200 h
  exact solves_pair.mpr ⟨A,B,e.le,bottom_one s A ha,bottom_one s B hb⟩
end TP
