import GUpper
import GGrowth
import Mathlib.Order.Lattice.Nat

/-! The threshold definitions and existence arguments from Final,
for the nine-source grid at every depth. -/
namespace GP
variable {n : ℕ}

theorem size_token (v : V n) : size (token v) = 1 := by
  classical
  unfold size
  rw [Finset.sum_eq_single v]
  · exact token_self _
  · intro w _ hw; simp [token,hw]
  · simp

def supportSize (D : Board n) := (Finset.univ.filter fun v => 0 < D v).card

theorem size_demand (n : ℕ) : size (demand n) = 2 := by
  rw [demand, size_add, size_token, size_token]

theorem support_demand (n : ℕ) : supportSize (demand n) = 2 := by
  classical
  have h : (Finset.univ.filter fun v => 0 < (demand n) v) = {goal false,goal true} := by
    ext v
    by_cases hf : v = goal false <;> by_cases ht : v = goal true <;> simp [demand,token,hf,ht]
  unfold supportSize
  rw [h]
  exact Finset.card_pair (by simp [goal])

private theorem remainder {A C : Board n} (le : A ≤ C) :
    ∃ B : Board n, B + A = C := by
  refine ⟨fun x => C x - A x, ?_⟩
  funext x
  exact Nat.sub_add_cancel (le x)

theorem Solves.more {A C D : Board n} (h : Solves A D) (le : A ≤ C) :
    Solves C D := by
  obtain ⟨B,rfl⟩ := remainder le
  obtain ⟨Z,s,hZ⟩ := h
  exact ⟨_,s.frame B, fun x => (hZ x).trans (Nat.le_add_left _ _)⟩

private theorem together {A B D E : Board n} (a : Solves A D) (b : Solves B E) :
    Solves (A + B) (D + E) := by
  obtain ⟨Z,s,hZ⟩ := a
  obtain ⟨Y,t,hY⟩ := b
  have h := s.frame B
  rw [add_comm B A, add_comm B Z] at h
  exact ⟨_, h.trans (t.frame Z), fun v => Nat.add_le_add (hZ v) (hY v)⟩

/-- All boards of at least m pebbles can meet demand D. -/
def threshold (D : Board n) (m : ℕ) := ∀ C : Board n, m ≤ size C → Solves C D

theorem threshold_exact (D : Board n) (m : ℕ) :
    threshold D m ↔ ∀ C : Board n, size C = m → Solves C D := by
  constructor
  · exact fun h C e => h C e.symm.le
  · intro h C hc
    obtain ⟨A,le,hs⟩ := taking C _ hc
    exact (h A hs).more le

noncomputable def stack (t : ℕ) (z₀ : V n) : Board n := fun z => t * token z₀ z

theorem size_stack (t : ℕ) (z₀ : V n) : size (stack t z₀) = t := by
  unfold size stack
  rw [← Finset.mul_sum]
  exact (congrArg (fun x => t * x) (size_token z₀)).trans (Nat.mul_one t)

theorem stack_two (z₀ : V n) : stack 2 z₀ = token z₀ + token z₀ := by
  funext z
  exact two_mul _

/-- Least threshold for a given demand. -/
noncomputable def targetNumber (D : Board n) := sInf {m : ℕ | threshold D m}

/-- Least threshold guaranteeing t pebbles at any one specified vertex. -/
noncomputable def pebblingNumber (n : ℕ) (t : ℕ) :=
  sInf {m : ℕ | ∀ z₀ : V n, threshold (stack t z₀) m}

/-- Least threshold guaranteeing every simultaneous demand of total size t. -/
noncomputable def arbitraryNumber (n : ℕ) (t : ℕ) :=
  sInf {m : ℕ | ∀ D : Board n, size D = t → threshold D m}

theorem target_min {D : Board n} {m : ℕ} (h : threshold D m) : targetNumber D ≤ m :=
  Nat.sInf_le (s := {k : ℕ | threshold D k}) h

theorem pebbling_min {t m : ℕ} (h : ∀ z₀ : V n, threshold (stack t z₀) m) :
    pebblingNumber n t ≤ m :=
  Nat.sInf_le (s := {k : ℕ | ∀ z₀ : V n, threshold (stack t z₀) k}) h

theorem arbitrary_min {t m : ℕ} (h : ∀ D : Board n, size D = t → threshold D m) :
    arbitraryNumber n t ≤ m :=
  Nat.sInf_le (s := {k : ℕ | ∀ D : Board n, size D = t → threshold D k}) h

/-- A coarse bound, ensuring existence of all the least numbers used here. -/
private theorem from_single (p : ℕ) (suff : ∀ v : V n, threshold (token v) p)
    (D : Board n) : threshold D (p * size D) := by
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
    have ih := from_single p suff E
    intro C hc
    rw [← se, Nat.mul_add, Nat.mul_one] at hc
    obtain ⟨A,ha,sa⟩ := taking C p (by omega)
    obtain ⟨B,hb⟩ := remainder ha
    have sb := congrArg size hb
    rw [size_add,sa] at sb
    have single := suff v A sa.symm.le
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

theorem finite_threshold (D : Board n) : threshold D (cap n * size D) := by
  apply from_single
  intro v A ha
  obtain ⟨Z,s,hZ⟩ := upper A ha v
  exact ⟨_,s,fun x => (Nat.le_add_right _ _).trans (hZ x)⟩

theorem target_spec (D : Board n) : threshold D (targetNumber D) :=
  Nat.sInf_mem (s := {m : ℕ | threshold D m}) ⟨_,finite_threshold D⟩

theorem pebbling_spec (t : ℕ) (z₀ : V n) : threshold (stack t z₀) (pebblingNumber n t) := by
  have h (v : V n) : threshold (stack t v) ((cap n)*t) := by
    simpa only [size_stack] using finite_threshold (stack t v)
  exact (Nat.sInf_mem (s := {m : ℕ | ∀ v : V n, threshold (stack t v) m}) ⟨_,h⟩) z₀

theorem arbitrary_spec (t : ℕ) (D : Board n) (hs : size D = t) :
    threshold D (arbitraryNumber n t) := by
  have h (E : Board n) (e : size E = t) : threshold E ((cap n)*t) := by
    simpa only [e] using finite_threshold E
  exact (Nat.sInf_mem (s := {m : ℕ | ∀ E : Board n, size E = t → threshold E m}) ⟨_,h⟩) D hs

theorem two_upper (n : ℕ) : pebblingNumber n 2 ≤ (cap n) := by
  apply Nat.sInf_le
  intro z₀ C hc
  rw [stack_two]
  exact upper C hc z₀

/-- The paper defines the t-fold number as the maximum of the rooted
thresholds. It agrees with the least uniform threshold used here. -/
theorem stack_maximum (n : ℕ) (t : ℕ) :
    (∀ v : V n, targetNumber (stack t v) ≤ pebblingNumber n t) ∧
    ∃ z₀ : V n, targetNumber (stack t z₀) = pebblingNumber n t := by
  have bound (v : V n) := target_min (pebbling_spec t v)
  refine ⟨bound, ?_⟩
  by_contra! h
  have strict (v : V n) := lt_of_le_of_ne (bound v) (h v)
  have cut : pebblingNumber n t ≤ pebblingNumber n t - 1 := by
    apply pebbling_min
    intro v C hc
    exact target_spec _ C (by have := strict v; omega)
  have := strict (src (0,0))
  omega

theorem arbitrary_maximum (n : ℕ) (t : ℕ) :
    (∀ D : Board n, size D = t → targetNumber D ≤ arbitraryNumber n t) ∧
    ∃ D : Board n, size D = t ∧ targetNumber D = arbitraryNumber n t := by
  have bound (D : Board n) (e : size D = t) := target_min (arbitrary_spec t D e)
  refine ⟨bound, ?_⟩
  by_contra! h
  have strict (D : Board n) (e : size D = t) := lt_of_le_of_ne (bound D e) (h D e)
  have cut : arbitraryNumber n t ≤ arbitraryNumber n t - 1 := by
    apply arbitrary_min
    intro D e C hc
    exact target_spec _ C (by have := strict D e; omega)
  have := strict (stack t (goal false)) (size_stack _ _)
  omega

theorem split_le (n : ℕ) : targetNumber (demand n) ≤ arbitraryNumber n 2 :=
  (arbitrary_maximum n 2).1 _ (size_demand n)

theorem twice (n : ℕ) : arbitraryNumber n 2 ≤ 2 * pebblingNumber n 2 := by
  apply arbitrary_min
  intro D hD
  have mul : 2 * pebblingNumber n 2 = pebblingNumber n 2 * size D := by
    rw [hD, Nat.mul_comm]
  rw [mul]
  apply from_single
  intro v A ha
  have h := pebbling_spec 2 v A ha
  rw [stack_two] at h
  obtain ⟨Z,s,hZ⟩ := h
  exact ⟨_,s,fun x => (Nat.le_add_right _ _).trans (hZ x)⟩

end GP
