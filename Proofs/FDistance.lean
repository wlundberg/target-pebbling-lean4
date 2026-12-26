import FCore
import Mathlib.Logic.Relation

/-!
Diameter and radius via explicit walks.  The bounds count edges, starting at
zero.  The parameter n is one less than the number of interior layers.
-/
namespace FP
variable {n : ℕ} {r : Bool}

/-- A walk of exactly k edges, with no restriction on repeats. -/
inductive Route : ℕ → V n r → V n r → Prop
 | refl (x : V n r) : Route 0 x x
 | tail {k : ℕ} {x y z : V n r} (p : Route k x y) (a : Adj y z) : Route (k+1) x z

/-- Two vertices are at distance at most k. -/
def Within (k : ℕ) (x y : V n r) := ∃ i ≤ k, Route i x y

/-- All pairs are within k steps, and no smaller uniform bound works. -/
def Diameter (n : ℕ) (r : Bool) (k : ℕ) : Prop :=
  (∀ x y : V n r, Within k x y) ∧
  ∀ m : ℕ, (∀ x y : V n r, Within m x y) → k ≤ m

/-- Some vertex reaches all others in k steps, and no smaller bound works. -/
def Radius (n : ℕ) (r : Bool) (k : ℕ) : Prop :=
  (∃ x : V n r, ∀ y, Within k x y) ∧
  ∀ m : ℕ, (∃ x : V n r, ∀ y, Within m x y) → k ≤ m

namespace Route
variable {k j : ℕ} {x y z : V n r}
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
variable {k j : ℕ} {x y z : V n r}
private theorem stay (x : V n r) (k : ℕ) : Within k x x :=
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

private theorem bound (a : Within k x y) (w : V n r → ℕ)
    (ok : ∀ u v, Adj u v → w v ≤ w u + 1) : w y ≤ w x + k := by
  obtain ⟨m,le,p⟩ := a
  suffices w y ≤ w x + m by omega
  clear le
  induction p with
  | refl => simp
  | tail _ e ih => have := ok _ _ e; omega
end Within

private theorem vertical (i j : Fin (n+1)) (l : L r) (h : i.val ≤ j.val) :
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

private theorem side (i : Fin (n+1)) (l t : L r) :
    Within 1 (site i l) (site i t) := by
  by_cases h : l = t
  · rw [h]; exact .stay _ _
  · exact .step (.side _ _ _ h)

private theorem from_source (s : S) (i : Fin (n+1)) (l : L r) :
    Within (i.val+2) (src s) (site i l) := by
  have p := vertical 0 i (.inr s : L r) (Nat.zero_le _)
  exact ((Within.step (.start s (.inr s) rfl)).trans (p.trans (side i _ l))).more (by simp; omega)

private theorem to_goal (i : Fin (n+1)) (l : L r) (b : Bool) :
    Within (n-i.val+2) (site i l) (goal b) := by
  let t : L r := .inr default
  have p := vertical i (Fin.last n) t (Nat.le_of_lt_succ i.isLt)
  exact ((side i l t).trans (p.trans (.step (.finish t b trivial)))).more (by simp; omega)

private theorem source_goal_upper (s : S) (b : Bool) :
    Within (n+2) (src s : V n r) (goal b) := by
  have p := vertical 0 (Fin.last n) (.inr s : L r) (Nat.zero_le _)
  exact ((Within.step (.start s (.inr s) rfl)).trans
    (p.trans (.step (.finish (.inr s) b trivial)))).more (by simp; omega)

private theorem across (i j : Fin (n+1)) (l t : L r) (k : ℕ)
    (h : i.val+1 ≤ j.val+k) (g : j.val+1 ≤ i.val+k) :
    Within k (site i l) (site j t) := by
  rcases Nat.le_total i.val j.val with le | le
  · exact ((vertical i j l le).trans (side j l t)).more (by omega)
  · exact ((vertical j i t le).trans (side i t l)).symm.more (by omega)

private theorem all_pairs (x y : V n r) : Within (n+2) x y := by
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

theorem paths (x y : V n r) : Relation.ReflTransGen Adj x y := by
  obtain ⟨_,_,p⟩ := all_pairs x y
  exact p.paths

private def level : V n r → ℕ
  | .inl _ => 0
  | .inr (.inl (i,_)) => i.val+1
  | .inr (.inr _) => n+2

private theorem level_ok (x y : V n r) (a : Adj x y) : level y ≤ level x + 1 := by
  cases a <;> simp [level] <;> omega

theorem source_goal_distance (n : ℕ) (r : Bool) (s : S) (b : Bool) (k : ℕ) :
    Within k (src s : V n r) (goal b) ↔ n+2 ≤ k := by
  constructor
  · intro a
    simpa [level,src,goal] using a.bound level level_ok
  · exact (source_goal_upper s b).more

theorem diameter (n : ℕ) (r : Bool) : Diameter n r (n+2) := by
  refine ⟨all_pairs,fun m h => ?_⟩
  exact (source_goal_distance n r default false m).mp (h _ _)

/- The extra unit records the horizontal detour needed to reach a column
    that misses the chosen source. -/
open scoped Classical in
private noncomputable def rank (s : S) : V n r → ℕ
  | .inl t => if s = t then 0 else 1
  | .inr (.inl (i,l)) => if covers l s then i.val+1 else i.val+2
  | .inr (.inr _) => n+2

private theorem rank_ok (s : S) (x y : V n r) (a : Adj x y) :
    rank s y ≤ rank s x + 1 := by
  cases a with
  | start t l h =>
    by_cases e : s = t
    · subst t
      simp [rank,h]
    · simp [rank,e]
      split <;> omega
  | _ => simp only [rank,Fin.val_last, Fin.val_zero]; (try split_ifs) <;> omega

private theorem one_miss (l : L r) : ∃ s, ¬ covers l s := by
  by_cases a : endsAt l false
  · obtain ⟨s,u,_⟩ := miss (m := .inr default) a trivial
    exact ⟨s,u⟩
  · have c : endsAt l true := by
      rcases l with ⟨b,p⟩ | t
      · cases b
        · exact (a rfl).elim
        · rfl
      · trivial
    obtain ⟨s,_,v⟩ := miss (l := .inr default) trivial c
    exact ⟨s,v⟩

/-- The least radius needed if the center is specified. -/
def Eccentricity (x : V n r) (k : ℕ) : Prop :=
  (∀ y, Within k x y) ∧ ∀ m : ℕ, (∀ y, Within m x y) → k ≤ m

theorem source_eccentricity (n : ℕ) (r : Bool) (s : S) :
    Eccentricity (src s : V n r) (n+2) :=
  ⟨all_pairs _, fun m h => (source_goal_distance n r s false m).mp (h _)⟩

theorem goal_eccentricity (n : ℕ) (r : Bool) (b : Bool) :
    Eccentricity (goal b : V n r) (n+2) :=
  ⟨all_pairs _, fun m h => (source_goal_distance n r default b m).mp (h _).symm⟩

def terminalOffset : L r → ℕ
  | .inl _ => 2
  | .inr _ => 1

open scoped Classical in
private noncomputable def downRank (b : Bool) : V n r → ℕ
  | .inl _ => n+2
  | .inr (.inl (i,l)) => if endsAt l b then n-i.val+1 else n-i.val+2
  | .inr (.inr c) => if b = c then 0 else 1

private theorem downRank_ok (b : Bool) (x y : V n r) (a : Adj x y) :
    downRank b y ≤ downRank b x + 1 := by
  cases a with
  | back l c h =>
    by_cases e : b = c
    · subst c; simp [downRank,h]
    · simp [downRank,e]; split <;> omega
  | _ => simp only [downRank,Fin.val_last,Fin.val_zero]; (try split_ifs) <;> omega

private theorem offset_upper (i : Fin (n+1)) (l : L r) (b : Bool) :
    Within (n-i.val+terminalOffset l) (site i l) (goal b) := by
  rcases l with ⟨a,p⟩ | s
  · exact to_goal i _ b
  · have p := vertical i (Fin.last n) (.inr s : L r) (Nat.le_of_lt_succ i.isLt)
    exact (p.trans (.step (.finish _ _ trivial))).more (by simp [terminalOffset])

private theorem offset_lower (i : Fin (n+1)) (l : L r) (k : ℕ)
    (h : ∀ y, Within k (site i l) y) : n-i.val+terminalOffset l ≤ k := by
  rcases l with ⟨a,p⟩ | s
  · have q : ¬ endsAt (.inl (a,p) : L r) (!a) := by
      change ¬a = !a
      cases a <;> decide
    have H := (h (goal (!a))).symm.bound (downRank (!a)) (downRank_ok _)
    simpa [downRank,terminalOffset,q] using H
  · have H := (h (goal false)).bound level level_ok
    simp [level] at H
    simp only [terminalOffset]; omega

theorem site_eccentricity (i : Fin (n+1)) (l : L r) :
    Eccentricity (site i l) (max (i.val+2) (n-i.val+terminalOffset l)) := by
  have pos : 1 ≤ terminalOffset l := by cases l <;> simp [terminalOffset]
  constructor
  · rintro (s | ⟨j,t⟩ | b)
    · exact (from_source s i l).symm.more (le_max_left _ _)
    · exact across i j l t _ (by omega) (by omega)
    · exact (offset_upper i l b).more (le_max_right _ _)
  · intro m h
    obtain ⟨s,hs⟩ := one_miss l
    have a := (h (src s)).symm.bound (rank s) (rank_ok s)
    simp [rank,hs] at a
    exact max_le a (offset_lower i l m h)

theorem radius : Radius 14 false 9 := by
  constructor
  · let l : L false := .inr default
    refine ⟨site 7 l, ?_⟩
    rintro (s | ⟨j,t⟩ | b)
    · exact (from_source s 7 l).symm
    · exact across 7 j l t _ (by change 7+1 ≤ _; omega) (by change _ ≤ 7+9; omega)
    · exact to_goal 7 l b
  · rintro k ⟨x,h⟩
    rcases x with s | ⟨i,l⟩ | b
    · have a := (source_goal_distance 14 false s false k).mp (h _)
      omega
    · by_cases mid : 7 ≤ i.val
      · obtain ⟨s,hs⟩ := one_miss l
        have a := (h (src s)).symm.bound (rank s) (rank_ok s)
        simp [rank,hs] at a
        omega
      · have a := (h (goal false)).bound level level_ok
        simp [level] at a
        omega
    · have a := (source_goal_distance 14 false default b k).mp (h _).symm
      omega
end FP

#print axioms FP.diameter
#print axioms FP.radius
#print axioms FP.site_eccentricity
