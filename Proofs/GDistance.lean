import GCore
import Mathlib.Logic.Relation

/-!
Diameter via explicit walks.  The bounds count edges, starting at
zero.  The parameter n is one less than the number of interior layers.
-/
namespace GP
variable {n : ℕ}

/-- A walk of exactly k edges, with no restriction on repeats. -/
inductive Route : ℕ → V n → V n → Prop
 | refl (x : V n) : Route 0 x x
 | tail {k : ℕ} {x y z : V n} (p : Route k x y) (a : Adj y z) : Route (k+1) x z

/-- Two vertices are at distance at most k. -/
def Within (k : ℕ) (x y : V n) := ∃ i ≤ k, Route i x y

/-- All pairs are within k steps, and no smaller uniform bound works. -/
def Diameter (n : ℕ) (k : ℕ) : Prop :=
  (∀ x y : V n, Within k x y) ∧
  ∀ m : ℕ, (∀ x y : V n, Within m x y) → k ≤ m

namespace Route
variable {k j : ℕ} {x y z : V n}
private theorem trans (a : Route k x y) (b : Route j y z) : Route (k+j) x z := by
  induction b with
  | refl => exact a
  | tail _ e ih => exact .tail (ih a) e

private theorem symm (p : Route k x y) : Route k y x := by
  induction p with
  | refl => exact .refl _
  | @tail j x u v _ e ih =>
    rw [add_comm]
    exact trans (.tail (.refl _) e.symm) ih

private theorem paths (p : Route k x y) : Relation.ReflTransGen Adj x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih e
end Route

namespace Within
variable {k j : ℕ} {x y z : V n}
private theorem stay (x : V n) (k : ℕ) : Within k x x :=
  ⟨0,Nat.zero_le k,.refl _⟩

private theorem step (e : Adj x y) : Within 1 x y :=
  ⟨1,le_rfl,.tail (.refl _) e⟩

private theorem trans (a : Within k x y) (b : Within j y z) : Within (k+j) x z := by
  obtain ⟨_,hk,p⟩ := a
  obtain ⟨_,hj,q⟩ := b
  exact ⟨_,Nat.add_le_add hk hj,p.trans q⟩

private theorem symm (a : Within k x y) : Within k y x := by
  obtain ⟨_,h,p⟩ := a
  exact ⟨_,h,p.symm⟩

private theorem more (a : Within k x y) (h : k ≤ j) : Within j x y := by
  obtain ⟨_,le,p⟩ := a
  exact ⟨_,le.trans h,p⟩

private theorem bound (a : Within k x y) (w : V n → ℕ)
    (ok : ∀ u v, Adj u v → w v ≤ w u + 1) : w y ≤ w x + k := by
  obtain ⟨m,le,p⟩ := a
  suffices w y ≤ w x + m by omega
  clear le
  induction p with
  | refl => simp
  | tail _ e ih => have := ok _ _ e; omega
end Within

private theorem vertical (i j : Fin (n+1)) (l : L) (h : i.val ≤ j.val) :
    Within (j.val-i.val) (site i l) (site j l) := by
  induction j using Fin.induction with
  | zero =>
    have eq : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    rw [eq]
    exact .stay _ _
  | succ j ih =>
    by_cases eq : i = j.succ
    · rw [eq]; exact .stay _ _
    have neq : i.val ≠ j.val + 1 := fun e => eq (Fin.ext e)
    have le : i.val ≤ j.castSucc.val := by simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢; omega
    exact ((ih le).trans (.step (.up j.castSucc j.succ l rfl))).more (by
      simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)

private theorem side (i : Fin (n+1)) (l t : L) :
    Within 1 (site i l) (site i t) := by
  by_cases h : l = t
  · rw [h]; exact .stay _ _
  · exact .step (.side _ _ _ h)

private theorem from_source (s : S) (i : Fin (n+1)) (l : L) :
    Within (i.val+2) (src s) (site i l) := by
  have p := vertical 0 i (priv s) (Nat.zero_le _)
  exact ((Within.step (.start s (priv s) (priv_covers s))).trans (p.trans (side i _ l))).more (by simp; omega)

private theorem to_goal (i : Fin (n+1)) (l : L) (b : Bool) :
    Within (n-i.val+2) (site i l) (goal b) := by
  let t := priv default
  have p := vertical i (Fin.last n) t (Nat.le_of_lt_succ i.isLt)
  exact ((side i l t).trans (p.trans (.step (.finish t b (priv_ends default b))))).more (by simp; omega)

private theorem source_goal_upper (s : S) (b : Bool) :
    Within (n+2) (src s : V n) (goal b) := by
  have p := vertical 0 (Fin.last n) (priv s) (Nat.zero_le _)
  exact ((Within.step (.start s (priv s) (priv_covers s))).trans
    (p.trans (.step (.finish (priv s) b (priv_ends s b))))).more (by simp; omega)

private theorem across (i j : Fin (n+1)) (l t : L) (k : ℕ)
    (h : i.val+1 ≤ j.val+k) (g : j.val+1 ≤ i.val+k) :
    Within k (site i l) (site j t) := by
  rcases Nat.le_total i.val j.val with le | le
  · exact ((vertical i j l le).trans (side j l t)).more (by omega)
  · exact ((vertical j i t le).trans (side i t l)).symm.more (by omega)

private theorem all_pairs (x y : V n) : Within (n+2) x y := by
  rcases x with s | ⟨i,l⟩ | b <;> rcases y with t | ⟨j,a⟩ | c
  · by_cases eq : s = t
    · rw [eq]; exact .stay _ _
    · exact (Within.step (.bottom _ _ eq)).more (by omega)
  · exact (from_source s j a).more (by omega)
  · exact source_goal_upper s c
  · exact (from_source t i l).symm.more (by omega)
  · exact across i j l a _ (by omega) (by omega)
  · exact (to_goal i l c).more (by omega)
  · exact (source_goal_upper t b).symm
  · exact (to_goal j a b).symm.more (by omega)
  · by_cases eq : b = c
    · rw [eq]; exact .stay _ _
    · exact (Within.step (.top _ _ eq)).more (by omega)

theorem paths (x y : V n) : Relation.ReflTransGen Adj x y := by
  obtain ⟨_,_,p⟩ := all_pairs x y
  exact p.paths

private def level : V n → ℕ
  | .inl _ => 0
  | .inr (.inl (i,_)) => i.val+1
  | .inr (.inr _) => n+2

private theorem level_ok (x y : V n) (a : Adj x y) : level y ≤ level x + 1 := by
  cases a <;> simp [level] <;> omega

theorem source_goal_distance (n : ℕ) (s : S) (b : Bool) (k : ℕ) :
    Within k (src s : V n) (goal b) ↔ n+2 ≤ k := by
  constructor
  · intro a
    simpa [level,src,goal] using a.bound level level_ok
  · exact (source_goal_upper s b).more

theorem diameter (n : ℕ) : Diameter n (n+2) := by
  refine ⟨all_pairs,fun m h => ?_⟩
  exact (source_goal_distance n default false m).mp (h _ _)

end GP

#print axioms GP.paths
#print axioms GP.diameter
