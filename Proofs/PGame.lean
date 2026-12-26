import GMain

/-! Graph-independent pebbling semantics. A move records its two endpoints and the
    untouched part of the board. Sequences are the reflexive transitive closure
    of this relation. Finiteness is needed only for masses and thresholds. -/
namespace GP.Game

variable {α : Type}

def Valid (E : α → α → Prop) : Prop :=
  Nonempty α ∧ (∀ x y, E x y → x ≠ y) ∧ (∀ x y, E x y → E y x) ∧
  ∀ x y, Relation.ReflTransGen E x y

abbrev Config (α : Type) := α → ℕ

open scoped Classical in
noncomputable def unitAt (v : α) : Config α := fun z => if z = v then 1 else 0

noncomputable def pileAt (t : ℕ) (v : α) : Config α := fun z => t * unitAt v z

def Move (E : α → α → Prop) (C Z : Config α) : Prop :=
  ∃ (x y : α) (R : Config α), E x y ∧
    C = R + (unitAt x + unitAt x) ∧ Z = R + unitAt y

def Meets (E : α → α → Prop) (C D : Config α) : Prop :=
  ∃ Z, Relation.ReflTransGen (Move E) C Z ∧ D ≤ Z

@[simp] theorem unitAt_self (v : α) : unitAt v v = 1 := by simp [unitAt]

private theorem rest {A C : Config α} (h : A ≤ C) : ∃ R, R + A = C := by
  refine ⟨fun x => C x - A x, ?_⟩
  funext x
  exact Nat.sub_add_cancel (h x)

/-- A legal sequence can leave any additional supply untouched. -/
private theorem frame {E : α → α → Prop} {A B : Config α}
    (h : Relation.ReflTransGen (Move E) A B) (R : Config α) :
    Relation.ReflTransGen (Move E) (R + A) (R + B) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨x,y,T,e,hx,hy⟩ := step
    exact .tail ih ⟨x,y,R+T,e,by rw [hx,add_assoc],by rw [hy,add_assoc]⟩

private theorem combine {E : α → α → Prop} {A B Z W : Config α}
    (a : Relation.ReflTransGen (Move E) A Z) (b : Relation.ReflTransGen (Move E) B W) :
    Relation.ReflTransGen (Move E) (A+B) (Z+W) := by
  have first := frame a B
  rw [add_comm B A, add_comm B Z] at first
  exact first.trans (frame b Z)

theorem Meets.more {E : α → α → Prop} {A C D : Config α}
    (a : Meets E A D) (h : A ≤ C) : Meets E C D := by
  obtain ⟨R,rfl⟩ := rest h
  obtain ⟨Z,hZ,le⟩ := a
  exact ⟨_,frame hZ R,fun z => (le z).trans (Nat.le_add_left _ _)⟩

theorem Meets.together {E : α → α → Prop} {A B D F : Config α}
    (a : Meets E A D) (b : Meets E B F) : Meets E (A+B) (D+F) := by
  obtain ⟨Z,hZ,le⟩ := a
  obtain ⟨W,hW,le'⟩ := b
  exact ⟨_,combine hZ hW,fun z => Nat.add_le_add (le z) (le' z)⟩

/-- Each extra edge doubles a sufficient pile at the start of the walk. -/
private theorem along {E : α → α → Prop} {x y : α} (h : Relation.ReflTransGen E x y) :
    ∃ k, Relation.ReflTransGen (Move E) (pileAt k x) (unitAt y) := by
  induction h with
  | refl =>
    refine ⟨1, ?_⟩
    rw [show pileAt 1 x = unitAt x by funext z; exact one_mul _]
  | @tail u v _ e ih =>
    obtain ⟨k,p⟩ := ih
    refine ⟨k+k, ?_⟩
    have eq : pileAt (k+k) x = pileAt k x + pileAt k x := by
      funext z
      exact Nat.add_mul _ _ _
    rw [eq]
    exact .tail (combine p p) ⟨u,v,0,e,(zero_add _).symm,(zero_add _).symm⟩

variable [Fintype α]

def mass (D : Config α) := ∑ x, D x

def Enough (E : α → α → Prop) (D : Config α) (m : ℕ) : Prop :=
  ∀ C, m ≤ mass C → Meets E C D

theorem mass_unit (v : α) : mass (unitAt v) = 1 := by
  classical
  unfold mass
  rw [Finset.sum_eq_single v]
  · exact unitAt_self _
  · intro w _ hw; simp [unitAt,hw]
  · simp

theorem mass_add (A B : Config α) : mass (A+B) = mass A + mass B := by
  simp only [mass, Pi.add_apply, Finset.sum_add_distrib]

theorem mass_pile (t : ℕ) (v : α) : mass (pileAt t v) = t := by
  unfold mass pileAt
  rw [← Finset.mul_sum]
  exact (congrArg (fun x => t * x) (mass_unit v)).trans (Nat.mul_one t)

omit [Fintype α] in
private theorem takingOn (C : Config α) (s : Finset α) (num : ℕ) (h : num ≤ ∑ v ∈ s, C v) :
    ∃ A : Config α, A ≤ C ∧ (∑ v ∈ s, A v) = num := by
  classical
  induction s using Finset.induction_on generalizing num with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact ⟨C, le_rfl, by rw [Finset.sum_empty]; omega⟩
  | @insert v s hv ih =>
    rw [Finset.sum_insert hv] at h
    obtain ⟨A,ha,hs⟩ := ih (num - C v) (by omega)
    let B : Config α := fun z => if z = v then min num (C v) else A z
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

private theorem taking (C : Config α) (num : ℕ) (h : num ≤ mass C) :
    ∃ A : Config α, A ≤ C ∧ mass A = num :=
  takingOn C Finset.univ num h

/-- The conventions with exactly m and at least m initial pebbles coincide. -/
theorem exact_size (E : α → α → Prop) (D : Config α) (m : ℕ) :
    Enough E D m ↔ ∀ C, mass C = m → Meets E C D := by
  constructor
  · exact fun h C e => h C e.symm.le
  · intro h C hc
    obtain ⟨A,le,hs⟩ := taking C _ hc
    exact (h A hs).more le

/-- Assign disjoint supplies of p pebbles to individual requested pebbles. -/
theorem from_one {E : α → α → Prop} (p : ℕ) (suff : ∀ v, Enough E (unitAt v) p)
    (D : Config α) : Enough E D (p * mass D) := by
  by_cases h : ∃ v, 0 < D v
  · obtain ⟨v,hv⟩ := h
    have le : unitAt v ≤ D := by
      intro z
      by_cases hz : z = v
      · subst z; rw [unitAt_self]; exact hv
      · simp [unitAt,hz]
    obtain ⟨D₀,he⟩ := rest le
    have se := congrArg mass he
    rw [mass_add, mass_unit] at se
    have ih := from_one p suff D₀
    intro C hc
    rw [← se, Nat.mul_add, Nat.mul_one] at hc
    obtain ⟨A,ha,sa⟩ := taking C p (by omega)
    obtain ⟨B,hb⟩ := rest ha
    have sb := congrArg mass hb
    rw [mass_add,sa] at sb
    have single := suff v A sa.symm.le
    rw [← he, ← hb]
    exact Meets.together (ih B (by omega)) single
  · intro C _
    refine ⟨C,.refl,?_⟩
    intro z
    have hz : D z = 0 := Nat.eq_zero_of_not_pos (fun p => h ⟨z,p⟩)
    rw [hz]; exact Nat.zero_le _
termination_by mass D
decreasing_by
  have t := congrArg mass he
  rw [mass_add, mass_unit] at t
  omega

/-- For each ordered pair choose a sufficient pile at the source. If a
    board exceeds the sum of all these costs, some source has enough
    pebbles for any one prescribed destination. -/
theorem finite_supply {E : α → α → Prop} (g : Valid E) :
    ∃ p, ∀ v, Enough E (unitAt v) p := by
  let k := fun x y => Classical.choose (along (g.2.2.2 x y))
  let total := fun x => ∑ y, k x y
  refine ⟨(∑ x, total x) + 1, ?_⟩
  intro v C hC
  have large : ∃ x, total x ≤ C x := by
    by_contra! h
    have le : mass C ≤ ∑ x, total x := Finset.sum_le_sum fun x _ => (h x).le
    omega
  obtain ⟨x,hx⟩ := large
  have hv : k x v ≤ total x := Finset.single_le_sum (f := k x)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have a : Meets E (pileAt (k x v) x) (unitAt v) :=
    ⟨_,Classical.choose_spec (along (g.2.2.2 x v)),le_rfl⟩
  apply a.more
  intro z
  by_cases hz : z = x
  · subst z
    simpa [pileAt] using hv.trans hx
  · simp [pileAt,unitAt,hz]

end GP.Game
