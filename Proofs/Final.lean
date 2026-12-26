import Upper
import Legal
import Lower
import Split
import Mathlib.Logic.Relation
import Mathlib.Order.Lattice.Nat

/-!
The weak and strong Target Conjectures fail on this connected simple graph.
All pebbling numbers below are least thresholds for ordinary finite sequences
of legal moves. Their defining sets are inhabited by explicit bounds.
-/

namespace TP

theorem graph_order : Fintype.card V = 914 := by
  simp [V, L, S, Choice]

theorem size_bad : size bad = 134400 := by
  simp [size, Fintype.sum_sum_type, bad, S]

theorem size_token (v : V) : size (token v) = 1 := by
  classical
  simp [size, token]

private def initial : S := (0,false,false)
private def lane : L := .inr initial

private theorem to_lane (i : Fin 15) :
    Relation.ReflTransGen Adj (src initial) (site i lane) := by
  induction i using Fin.induction with
  | zero => exact .single (.start initial lane rfl)
  | succ i ih => exact ih.tail (.up i.castSucc i.succ lane rfl)

private theorem from_initial (z : V) :
    Relation.ReflTransGen Adj (src initial) z := by
  rcases z with s | ⟨i,l⟩ | b
  · by_cases h : initial = s
    · rw [h]
    · exact .single (.bottom _ _ h)
  · by_cases h : lane = l
    · subst l; exact to_lane i
    · exact (to_lane i).tail (.side _ _ _ h)
  · exact (to_lane 14).tail (.finish lane b trivial)

theorem connected (x y : V) : Relation.ReflTransGen Adj x y := by
  have rev {z : V} (h : Relation.ReflTransGen Adj (src initial) z) :
      Relation.ReflTransGen Adj z (src initial) := by
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact .head e.symm ih
  exact (rev (from_initial x)).trans (from_initial y)

noncomputable def demand : Board := token (goal false) + token (goal true)

def supportSize (D : Board) := (Finset.univ.filter fun v => 0 < D v).card

theorem size_demand : size demand = 2 := by
  rw [demand, size_add, size_token, size_token]

theorem support_demand : supportSize demand = 2 := by
  classical
  have h : (Finset.univ.filter fun v => 0 < demand v) = {goal false,goal true} := by
    ext v
    by_cases hf : v = goal false <;> by_cases ht : v = goal true <;> simp [demand,token,hf,ht]
  unfold supportSize
  rw [h]
  exact Finset.card_pair (by simp [goal])

/-- This configuration cannot meet the specified simultaneous demand. -/
theorem bad_fails : ¬ Solves bad demand := by
  intro h
  obtain ⟨A,B,hAB,ha,hb⟩ := solves_pair.mp h
  exact lower A B hAB ha hb

private theorem remainder {A C : Board} (le : A ≤ C) :
    ∃ B : Board, B + A = C := by
  refine ⟨fun x => C x - A x, ?_⟩
  funext x
  exact Nat.sub_add_cancel (le x)

theorem Solves.more {A C D : Board} (h : Solves A D) (le : A ≤ C) :
    Solves C D := by
  obtain ⟨B,rfl⟩ := remainder le
  obtain ⟨Z,s,hZ⟩ := h
  exact ⟨_,s.frame B, fun x => (hZ x).trans (Nat.le_add_left _ _)⟩

private theorem together {A B D E : Board} (a : Solves A D) (b : Solves B E) :
    Solves (A + B) (D + E) := by
  obtain ⟨Z,s,hZ⟩ := a
  obtain ⟨Y,t,hY⟩ := b
  have h := s.frame B
  rw [add_comm B A, add_comm B Z] at h
  exact ⟨_, h.trans (t.frame Z), fun v => Nat.add_le_add (hZ v) (hY v)⟩

/-- All boards of at least m pebbles can meet demand D. -/
def threshold (D : Board) (m : ℕ) := ∀ C : Board, m ≤ size C → Solves C D

theorem threshold_exact (D : Board) (m : ℕ) :
    threshold D m ↔ ∀ C : Board, size C = m → Solves C D := by
  constructor
  · exact fun h C e => h C e.symm.le
  · intro h C hc
    obtain ⟨A,le,hs⟩ := taking C _ hc
    exact (h A hs).more le

noncomputable def stack (t : ℕ) (r : V) : Board := fun z => t * token r z

theorem size_stack (t : ℕ) (r : V) : size (stack t r) = t := by
  unfold size stack
  rw [← Finset.mul_sum]
  exact (congrArg (fun x => t * x) (size_token r)).trans (Nat.mul_one t)

theorem stack_two (r : V) : stack 2 r = token r + token r := by
  funext z
  exact two_mul _

/-- Least threshold for a given demand. -/
noncomputable def targetNumber (D : Board) := sInf {m : ℕ | threshold D m}

/-- Least threshold guaranteeing t pebbles at any one specified vertex. -/
noncomputable def pebblingNumber (t : ℕ) :=
  sInf {m : ℕ | ∀ r : V, threshold (stack t r) m}

/-- Least threshold guaranteeing every simultaneous demand of total size t. -/
noncomputable def arbitraryNumber (t : ℕ) :=
  sInf {m : ℕ | ∀ D : Board, size D = t → threshold D m}

def WeakTarget : Prop :=
  ∀ D : Board, 0 < size D → targetNumber D ≤ pebblingNumber (size D)

def StrongTarget : Prop :=
  ∀ D : Board, 0 < size D → targetNumber D + supportSize D ≤ pebblingNumber (size D) + 1

theorem target_min {D : Board} {m : ℕ} (h : threshold D m) : targetNumber D ≤ m :=
  Nat.sInf_le (s := {n : ℕ | threshold D n}) h

theorem pebbling_min {t m : ℕ} (h : ∀ r : V, threshold (stack t r) m) :
    pebblingNumber t ≤ m :=
  Nat.sInf_le (s := {n : ℕ | ∀ r : V, threshold (stack t r) n}) h

theorem arbitrary_min {t m : ℕ} (h : ∀ D : Board, size D = t → threshold D m) :
    arbitraryNumber t ≤ m :=
  Nat.sInf_le (s := {n : ℕ | ∀ D : Board, size D = t → threshold D n}) h

/-- A coarse bound, ensuring existence of all the least numbers used here. -/
theorem finite_threshold (D : Board) : threshold D (134400 * size D) := by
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
    obtain ⟨A,ha,sa⟩ := taking C 134400 (by omega)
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

theorem target_spec (D : Board) : threshold D (targetNumber D) :=
  Nat.sInf_mem (s := {m : ℕ | threshold D m}) ⟨_,finite_threshold D⟩

theorem pebbling_spec (t : ℕ) (r : V) : threshold (stack t r) (pebblingNumber t) := by
  have h (v : V) : threshold (stack t v) (134400*t) := by
    simpa only [size_stack] using finite_threshold (stack t v)
  exact (Nat.sInf_mem (s := {m : ℕ | ∀ v : V, threshold (stack t v) m}) ⟨_,h⟩) r

theorem arbitrary_spec (t : ℕ) (D : Board) (hs : size D = t) :
    threshold D (arbitraryNumber t) := by
  have h (E : Board) (e : size E = t) : threshold E (134400*t) := by
    simpa only [e] using finite_threshold E
  exact (Nat.sInf_mem (s := {m : ℕ | ∀ E : Board, size E = t → threshold E m}) ⟨_,h⟩) D hs

theorem two_upper : pebblingNumber 2 ≤ 134400 := by
  apply Nat.sInf_le
  intro r C hc
  rw [stack_two]
  exact upper C hc r

theorem split_lower : 134400 < targetNumber demand := by
  by_contra! h
  exact bad_fails (target_spec demand bad (h.trans size_bad.symm.le))

theorem target_gap : pebblingNumber 2 < targetNumber demand :=
  lt_of_le_of_lt (two_upper) (split_lower)

theorem weak_target_false : ¬ WeakTarget := by
  intro h
  have hb := h demand (by rw [size_demand]; decide)
  rw [size_demand] at hb
  exact Nat.not_le_of_lt (target_gap) hb

theorem strong_target_false : ¬ StrongTarget := by
  intro h
  have hb := h demand (by rw [size_demand]; decide)
  rw [size_demand,support_demand] at hb
  have := target_gap
  omega

/-- Strict failure in the notation of Conjecture 3.1 of t-Pebbling and Extensions. -/
theorem original_gap : pebblingNumber 2 < arbitraryNumber 2 := by
  have h : 134400 < arbitraryNumber 2 := by
    by_contra! le
    exact bad_fails (arbitrary_spec 2 demand size_demand bad (le.trans size_bad.symm.le))
  exact lt_of_le_of_lt (two_upper) h

/-- The paper defines the t-fold number as the maximum of the rooted
thresholds. It agrees with the least uniform threshold used here. -/
theorem stack_maximum (t : ℕ) :
    (∀ v, targetNumber (stack t v) ≤ pebblingNumber t) ∧
    ∃ r, targetNumber (stack t r) = pebblingNumber t := by
  have bound (v : V) := target_min (pebbling_spec t v)
  refine ⟨bound, ?_⟩
  by_contra! h
  have strict (v : V) := lt_of_le_of_ne (bound v) (h v)
  have cut : pebblingNumber t ≤ pebblingNumber t - 1 := by
    apply pebbling_min
    intro v C hc
    exact target_spec _ C (by have := strict v; omega)
  have := strict (src initial)
  omega

/-- Hurlbert and Seddiq, arXiv:2011.10623v3, page 3, Conjecture 1.
The threshold of the exhibited target exceeds every stacked threshold. -/
theorem hurlbert_seddiq_counterexample :
    size demand = 2 ∧
    (∀ r, targetNumber (stack (size demand) r) < targetNumber demand) ∧
    pebblingNumber (size demand) < targetNumber demand := by
  rw [size_demand]
  exact ⟨rfl, fun r => lt_of_le_of_lt ((stack_maximum 2).1 r) target_gap, target_gap⟩

/-- One finite, connected, simple graph and one two-vertex demand
    violating both Target Conjectures and the original equality. -/
theorem counterexample :
    Fintype.card V = 914 ∧
    (∀ x y, Adj x y → x ≠ y) ∧ (∀ x y, Adj x y → Adj y x) ∧
    (∀ x y, Relation.ReflTransGen Adj x y) ∧
    size bad = 134400 ∧ size demand = 2 ∧ supportSize demand = 2 ∧
    ¬ Solves bad demand ∧
    pebblingNumber 2 ≤ 134400 ∧ 134400 < targetNumber demand ∧
    pebblingNumber 2 < arbitraryNumber 2 ∧ ¬ WeakTarget ∧ ¬ StrongTarget ∧
    (∀ r, targetNumber (stack (size demand) r) < targetNumber demand) ∧
    (∃ r, targetNumber (stack 2 r) = pebblingNumber 2) :=
  ⟨graph_order, fun _ _ h => h.ne, fun _ _ h => h.symm, connected,
   size_bad, size_demand, support_demand, bad_fails, two_upper, split_lower,
   original_gap, weak_target_false, strong_target_false,
   hurlbert_seddiq_counterexample.2.1, (stack_maximum 2).2⟩

end TP
#print axioms TP.weak_target_false
#print axioms TP.strong_target_false
#print axioms TP.original_gap
#print axioms TP.hurlbert_seddiq_counterexample
#print axioms TP.counterexample
