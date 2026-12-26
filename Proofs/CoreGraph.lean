import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Basic

namespace TP

abbrev S := Fin 3 × Bool × Bool
abbrev Choice := Fin 3 × (Fin 3 → Bool)
abbrev L := (Bool × Choice) ⊕ S
abbrev V := S ⊕ ((Fin 15 × L) ⊕ Bool)
abbrev Board := V → ℕ
abbrev src (s : S) : V := .inl s
abbrev site (i : Fin 15) (l : L) : V := .inr (.inl (i,l))
abbrev goal (b : Bool) : V := .inr (.inr b)
def fits (b : Bool) (p : Choice) (s : S) : Prop :=
  s.1 = p.1 ∨ (if b then s.2.2 else s.2.1) = p.2 s.1
instance (b : Bool) (p : Choice) (s : S) : Decidable (fits b p s) := by unfold fits; infer_instance

def covers (l : L) (s : S) : Prop :=
  match l with
  | .inl (b,p) => fits b p s
  | .inr t => s = t

def endsAt (l : L) (b : Bool) : Prop :=
  match l with
  | .inl (a,_) => a = b
  | .inr _ => True

inductive Adj : V → V → Prop
 | bottom (s t : S) (ne : s ≠ t) : Adj (src s) (src t)
 | top (b c : Bool) (ne : b ≠ c) : Adj (goal b) (goal c)
 | side (i : Fin 15) (l m : L) (ne : l ≠ m) : Adj (site i l) (site i m)
 | start (s : S) (l : L) (h : covers l s) : Adj (src s) (site 0 l)
 | ret (s : S) (l : L) (h : covers l s) : Adj (site 0 l) (src s)
 | up (i j : Fin 15) (l : L) (h : i.val + 1 = j.val) : Adj (site i l) (site j l)
 | down (i j : Fin 15) (l : L) (h : i.val + 1 = j.val) : Adj (site j l) (site i l)
 | finish (l : L) (b : Bool) (h : endsAt l b) : Adj (site 14 l) (goal b)
 | back (l : L) (b : Bool) (h : endsAt l b) : Adj (goal b) (site 14 l)

inductive Can : Board → V → Prop
 | here {C : Board} {v : V} (h : 1 ≤ C v) : Can C v
 | join {A B C : Board} {x y : V} (e : Adj x y) (le : A+B ≤ C)
        (a : Can A x) (b : Can B x) : Can C y

def bad : Board
 | .inl _ => 11200
 | .inr _ => 0
end TP

namespace TP
theorem Adj.ne {x y : V} (h : Adj x y) : x ≠ y := by
  cases h <;> simp [src, site, goal, Fin.ext_iff] at * <;> omega
theorem Adj.symm {x y : V} (h : Adj x y) : Adj y x := by
  cases h with
  | bottom s t ne => exact .bottom _ _ ne.symm
  | top b c ne => exact .top _ _ ne.symm
  | side i l m ne => exact .side _ _ _ ne.symm
  | start s l h => exact .ret s l h
  | ret s l h => exact .start s l h
  | up i j l h => exact .down i j l h
  | down i j l h => exact .up i j l h
  | finish l b h => exact .back l b h
  | back l b h => exact .finish l b h
end TP
