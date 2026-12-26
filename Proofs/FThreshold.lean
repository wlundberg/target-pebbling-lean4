import FUpper
import FGrowth
import Mathlib.Order.Lattice.Nat

/-! The threshold definitions and existence arguments from Final,
uniformly for both families. -/
namespace FP
variable {n : ℕ} {r : Bool}

theorem size_token (v : V n r) : size (token v) = 1 := by
  classical
  unfold size
  rw [Finset.sum_eq_single v]
  · exact token_self _
  · intro w _ hw; simp [token,hw]
  · simp

def supportSize (D : Board n r) := (Finset.univ.filter fun v => 0 < D v).card

theorem size_demand (n : ℕ) (r : Bool) : size (demand n r) = 2 := by
  rw [demand, size_add, size_token, size_token]

theorem support_demand (n : ℕ) (r : Bool) : supportSize (demand n r) = 2 := by
  classical
  have h : (Finset.univ.filter fun v => 0 < (demand n r) v) = {goal false,goal true} := by
    ext v
    by_cases hf : v = goal false <;> by_cases ht : v = goal true <;> simp [demand,token,hf,ht]
  unfold supportSize
  rw [h]
  exact Finset.card_pair (by simp [goal])

private theorem remainder {A C : Board n r} (le : A ≤ C) :
    ∃ B : Board n r, B + A = C := by
  refine ⟨fun x => C x - A x, ?_⟩
  funext x
  exact Nat.sub_add_cancel (le x)

theorem Solves.more {A C D : Board n r} (h : Solves A D) (le : A ≤ C) :
    Solves C D := by
  obtain ⟨B,rfl⟩ := remainder le
  obtain ⟨Z,s,hZ⟩ := h
  exact ⟨_,s.frame B, fun x => (hZ x).trans (Nat.le_add_left _ _)⟩

private theorem together {A B D E : Board n r} (a : Solves A D) (b : Solves B E) :
    Solves (A + B) (D + E) := by
  obtain ⟨Z,s,hZ⟩ := a
  obtain ⟨Y,t,hY⟩ := b
  have h := s.frame B
  rw [add_comm B A, add_comm B Z] at h
  exact ⟨_, h.trans (t.frame Z), fun v => Nat.add_le_add (hZ v) (hY v)⟩

/-- All boards of at least m pebbles can meet demand D. -/
def threshold (D : Board n r) (m : ℕ) := ∀ C : Board n r, m ≤ size C → Solves C D

theorem threshold_exact (D : Board n r) (m : ℕ) :
    threshold D m ↔ ∀ C : Board n r, size C = m → Solves C D := by
  constructor
  · exact fun h C e => h C e.symm.le
  · intro h C hc
    obtain ⟨A,le,hs⟩ := taking C _ hc
    exact (h A hs).more le

noncomputable def stack (t : ℕ) (z₀ : V n r) : Board n r := fun z => t * token z₀ z

theorem size_stack (t : ℕ) (z₀ : V n r) : size (stack t z₀) = t := by
  unfold size stack
  rw [← Finset.mul_sum]
  exact (congrArg (fun x => t * x) (size_token z₀)).trans (Nat.mul_one t)

theorem stack_two (z₀ : V n r) : stack 2 z₀ = token z₀ + token z₀ := by
  funext z
  exact two_mul _

/-- Least threshold for a given demand. -/
noncomputable def targetNumber (D : Board n r) := sInf {m : ℕ | threshold D m}

/-- Least threshold guaranteeing t pebbles at any one specified vertex. -/
noncomputable def pebblingNumber (n : ℕ) (r : Bool) (t : ℕ) :=
  sInf {m : ℕ | ∀ z₀ : V n r, threshold (stack t z₀) m}

/-- Least threshold guaranteeing every simultaneous demand of total size t. -/
noncomputable def arbitraryNumber (n : ℕ) (r : Bool) (t : ℕ) :=
  sInf {m : ℕ | ∀ D : Board n r, size D = t → threshold D m}

theorem target_min {D : Board n r} {m : ℕ} (h : threshold D m) : targetNumber D ≤ m :=
  Nat.sInf_le (s := {k : ℕ | threshold D k}) h

theorem pebbling_min {t m : ℕ} (h : ∀ z₀ : V n r, threshold (stack t z₀) m) :
    pebblingNumber n r t ≤ m :=
  Nat.sInf_le (s := {k : ℕ | ∀ z₀ : V n r, threshold (stack t z₀) k}) h

theorem arbitrary_min {t m : ℕ} (h : ∀ D : Board n r, size D = t → threshold D m) :
    arbitraryNumber n r t ≤ m :=
  Nat.sInf_le (s := {k : ℕ | ∀ D : Board n r, size D = t → threshold D k}) h

/-- A coarse bound, ensuring existence of all the least numbers used here. -/
theorem finite_threshold (D : Board n r) : threshold D ((cap n r) * size D) := by
  by_cases h : ∃ v, 0 < D v
  · obtain ⟨v,hv⟩ := h
    have le : token v ≤ D := by
      intro z
      by_cases hz : z = v
      · subst z; rw [token_self]; exact hv
      · simp [token,hz]
    obtain ⟨E,he⟩ := remainder le
    have se := congrArg size he
    rw [size_add, size_token] at se
    have ih := finite_threshold E
    intro C hc
    rw [← se, Nat.mul_add, Nat.mul_one] at hc
    obtain ⟨A,ha,sa⟩ := taking C (cap n r) (by omega)
    obtain ⟨B,hb⟩ := remainder ha
    have sb := congrArg size hb
    rw [size_add,sa] at sb
    have single : Solves A (token v) := by
      obtain ⟨Z,s,hZ⟩ := upper A sa.symm.le v
      exact ⟨_,s,fun x => (Nat.le_add_right _ _).trans (hZ x)⟩
    rw [← he, ← hb]
    exact together (ih B (by omega)) single
  · intro C _
    refine ⟨C,.refl C,?_⟩
    intro z
    have hz : D z = 0 := Nat.eq_zero_of_not_pos (fun p => h ⟨z,p⟩)
    rw [hz]; exact Nat.zero_le _
termination_by size D
decreasing_by
  have t := congrArg size he
  rw [size_add, size_token] at t
  omega

theorem target_spec (D : Board n r) : threshold D (targetNumber D) :=
  Nat.sInf_mem (s := {m : ℕ | threshold D m}) ⟨_,finite_threshold D⟩

theorem pebbling_spec (t : ℕ) (z₀ : V n r) : threshold (stack t z₀) (pebblingNumber n r t) := by
  have h (v : V n r) : threshold (stack t v) ((cap n r)*t) := by
    simpa only [size_stack] using finite_threshold (stack t v)
  exact (Nat.sInf_mem (s := {m : ℕ | ∀ v : V n r, threshold (stack t v) m}) ⟨_,h⟩) z₀

theorem arbitrary_spec (t : ℕ) (D : Board n r) (hs : size D = t) :
    threshold D (arbitraryNumber n r t) := by
  have h (E : Board n r) (e : size E = t) : threshold E ((cap n r)*t) := by
    simpa only [e] using finite_threshold E
  exact (Nat.sInf_mem (s := {m : ℕ | ∀ E : Board n r, size E = t → threshold E m}) ⟨_,h⟩) D hs

theorem two_upper (n : ℕ) (r : Bool) : pebblingNumber n r 2 ≤ (cap n r) := by
  apply Nat.sInf_le
  intro z₀ C hc
  rw [stack_two]
  exact upper C hc z₀

/-- The paper defines the t-fold number as the maximum of the rooted
thresholds. It agrees with the least uniform threshold used here. -/
theorem stack_maximum (n : ℕ) (r : Bool) (t : ℕ) :
    (∀ v : V n r, targetNumber (stack t v) ≤ pebblingNumber n r t) ∧
    ∃ z₀ : V n r, targetNumber (stack t z₀) = pebblingNumber n r t := by
  have bound (v : V n r) := target_min (pebbling_spec t v)
  refine ⟨bound, ?_⟩
  by_contra! h
  have strict (v : V n r) := lt_of_le_of_ne (bound v) (h v)
  have cut : pebblingNumber n r t ≤ pebblingNumber n r t - 1 := by
    apply pebbling_min
    intro v C hc
    exact target_spec _ C (by have := strict v; omega)
  have := strict (src (0,false,false))
  omega

theorem arbitrary_maximum (n : ℕ) (r : Bool) (t : ℕ) :
    (∀ D : Board n r, size D = t → targetNumber D ≤ arbitraryNumber n r t) ∧
    ∃ D : Board n r, size D = t ∧ targetNumber D = arbitraryNumber n r t := by
  have bound (D : Board n r) (e : size D = t) := target_min (arbitrary_spec t D e)
  refine ⟨bound, ?_⟩
  by_contra! h
  have strict (D : Board n r) (e : size D = t) := lt_of_le_of_ne (bound D e) (h D e)
  have cut : arbitraryNumber n r t ≤ arbitraryNumber n r t - 1 := by
    apply arbitrary_min
    intro D e C hc
    exact target_spec _ C (by have := strict D e; omega)
  have := strict (stack t (goal false)) (size_stack _ _)
  omega

theorem twice (n : ℕ) (r : Bool) :
    targetNumber (demand n r) ≤ 2 * pebblingNumber n r 2 := by
  apply target_min
  intro C hc
  obtain ⟨A,ha,sa⟩ := taking C (pebblingNumber n r 2) (by omega)
  obtain ⟨B,hb⟩ := remainder ha
  have sb := congrArg size hb
  rw [size_add,sa] at sb
  have one (D : Board n r) (le : pebblingNumber n r 2 ≤ size D) (b : Bool) :
      Solves D (token (goal b)) := by
    have s := pebbling_spec 2 (goal b) D le
    rw [stack_two] at s
    obtain ⟨Z,h,hZ⟩ := s
    exact ⟨_,h,fun x => (Nat.le_add_right _ _).trans (hZ x)⟩
  rw [← hb]
  exact together (one B (by omega) false) (one A sa.symm.le true)

end FP
