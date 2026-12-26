import GCore

/-!
Standard pebbling moves and equivalence with disjoint derivation trees.

In Steps.step, R is the remainder of the board after taking two pebbles
at x. The recursive premise starts with exactly one new pebble at y.
This presentation uses ordinary addition only, avoiding truncated subtraction.
-/

namespace GP
variable {n : ℕ}

open scoped Classical in
noncomputable def token (v : V n) : Board n := fun z => if z = v then 1 else 0

@[simp] theorem token_self (v : V n) : token v v = 1 := by simp [token]

inductive Steps : Board n → Board n → Prop
 | refl (C : Board n) : Steps C C
 | step {R Z : Board n} {x y : V n} (e : Adj x y)
     (rest : Steps (R + token y) Z) :
     Steps (R + (token x + token x)) Z

def Solves (C D : Board n) : Prop := ∃ Z, Steps C Z ∧ D ≤ Z

theorem Can.mono {A B : Board n} {x : V n} (h : Can A x) (le : A ≤ B) : Can B x := by
  cases h with
  | here hx => exact .here (hx.trans (le _))
  | join e h' a b => exact .join e (h'.trans le) a b

private theorem token_can (v : V n) : Can (token v) v :=
  .here (token_self v).symm.le

theorem Steps.trans {C D Z : Board n} (s : Steps C D) (t : Steps D Z) : Steps C Z := by
  induction s with
  | refl _ => exact t
  | step e _ ih => exact .step e (ih t)

theorem Steps.frame {A B : Board n} (s : Steps A B) (R : Board n) :
    Steps (R + A) (R + B) := by
  induction s with
  | refl _ => exact .refl _
  | @step T Z x y e _ ih =>
    rw [← add_assoc] at ih ⊢
    exact .step e ih

private theorem take_remainder {A C : Board n} (h : A ≤ C) : ∃ R : Board n, C = R + A := by
  refine ⟨fun z => C z - A z, ?_⟩
  funext z
  exact (Nat.sub_add_cancel (h z)).symm

private theorem combine_steps {A B C : Board n} {x y : V n} (le : A+B ≤ C)
    (a : ∃ R : Board n, Steps A (R + token x))
    (b : ∃ R : Board n, Steps B (R + token y)) :
    ∃ R : Board n, Steps C (R + (token x + token y)) := by
  obtain ⟨D,rfl⟩ := take_remainder le
  obtain ⟨P,s⟩ := a
  obtain ⟨Q,t⟩ := b
  have first := s.frame B
  rw [add_comm B A, add_comm B (P + token x)] at first
  have both := first.trans (t.frame (P + token x))
  refine ⟨D + (P + Q), ?_⟩
  convert both.frame D using 1
  ac_rfl

theorem Can.steps {A : Board n} {x : V n} (h : Can A x) :
    ∃ R : Board n, Steps A (R + token x) := by
  induction h with
  | @here C v hv =>
    have le : token v ≤ C := by
      intro z
      by_cases hz : z = v
      · subst z
        simpa using hv
      · simp [token, hz]
    obtain ⟨D,hd⟩ := take_remainder le
    exact ⟨D, hd ▸ Steps.refl C⟩
  | join e le _ _ a b =>
    obtain ⟨R,s⟩ := combine_steps le a b
    exact ⟨R, s.trans (.step e (.refl _))⟩

/-- At most one of two disjoint resource requests must use a given new pebble. -/
private theorem split_one {A B C : Board n} {v : V n} (h : A + B ≤ C + token v) :
    ∃ J K : Board n, J + K ≤ C ∧
      ((A ≤ J + token v ∧ B ≤ K) ∨ (A ≤ J ∧ B ≤ K + token v)) := by
  have claim (z : V n) : A z + B z ≤ C z + token v z := h z
  by_cases ha : A v ≤ C v
  · have le : A ≤ C := by
      intro z
      change A z ≤ C z
      by_cases hz : z = v
      · exact hz ▸ ha
      · have d := claim z
        simp [token,hz] at d
        omega
    obtain ⟨D,hd⟩ := take_remainder le
    subst C
    refine ⟨A,D,(add_comm A D).le,.inr ⟨le_rfl,?_⟩⟩
    intro z
    have := claim z
    simp only [Pi.add_apply] at this ⊢
    omega
  · have le : B ≤ C := by
      intro z
      change B z ≤ C z
      have d := claim z
      by_cases hz : z = v
      · subst z
        rw [token_self] at d
        omega
      · simp [token,hz] at d
        omega
    obtain ⟨D,hd⟩ := take_remainder le
    subst C
    refine ⟨D,B,le_rfl,.inl ⟨?_,le_rfl⟩⟩
    intro z
    have := claim z
    simp only [Pi.add_apply] at this ⊢
    omega

private theorem add_budget {A B C : Board n} (h : A+B ≤ C) (P : Board n) :
    (A + P) + B ≤ C + P ∧ A + (B + P) ≤ C + P := by
  constructor <;> intro z <;> have d : A z + B z ≤ C z := h z <;>
    simp only [Pi.add_apply] <;> omega

/-- Replace a newly deposited pebble by a derivation of it from fresh resources. -/
private theorem replace_one {A P : Board n} {x v : V n} (a : Can A x) (p : Can P v)
    {C : Board n} (h : A ≤ C + token v) : Can (C + P) x := by
  induction a generalizing C with
  | @here D z hz =>
    by_cases he : z = v
    · subst z
      exact p.mono (fun w => Nat.le_add_left _ _)
    · apply Can.here
      have hv : D z ≤ C z + token v z := h z
      simp [token, he] at hv
      exact (hz.trans hv).trans (Nat.le_add_right _ _)
  | join e le a b iha ihb =>
    obtain ⟨J,K,cap,use⟩ := split_one (le.trans h)
    rcases use with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact .join e (add_budget cap P).1 (iha ha) (b.mono hb)
    · exact .join e (add_budget cap P).2 (a.mono ha) (ihb hb)

theorem solves_pair {C : Board n} {x y : V n} :
    Solves C (token x + token y) ↔
      ∃ A B : Board n, A + B ≤ C ∧ Can A x ∧ Can B y := by
  constructor
  · rintro ⟨Z,s,h⟩
    induction s with
    | refl _ => exact ⟨_,_,h,token_can x,token_can y⟩
    | @step R W u v e _ ih =>
      obtain ⟨A,B,le,a,b⟩ := ih h
      have p : Can (token u + token u) v :=
        .join e le_rfl (token_can u) (token_can u)
      obtain ⟨J,K,cap,use⟩ := split_one le
      rcases use with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨_,_,(add_budget cap _).1,replace_one a p ha,b.mono hb⟩
      · exact ⟨_,_,(add_budget cap _).2,a.mono ha,replace_one b p hb⟩
  · rintro ⟨A,B,le,a,b⟩
    obtain ⟨R,s⟩ := combine_steps le a.steps b.steps
    exact ⟨_,s,fun z => Nat.le_add_left _ _⟩

noncomputable def demand (n : ℕ) : Board n := token (goal false) + token (goal true)

end GP

