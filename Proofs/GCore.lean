import FCore

/-! A square of nine sources with three labels of each kind.
Here n is the number of vertical edges in a lane and d = n + 1. -/
namespace GP

abbrev S := Fin 3 × Fin 3
abbrev L := (Bool × Fin 3) ⊕ Fin 3
abbrev V (n : ℕ) := S ⊕ ((Fin (n+1) × L) ⊕ Bool)
abbrev Board (n : ℕ) := V n → ℕ
variable {n : ℕ}

abbrev src (s : S) : V n := .inl s
abbrev site (i : Fin (n+1)) (l : L) : V n := .inr (.inl (i,l))
abbrev goal (b : Bool) : V n := .inr (.inr b)
def size (C : Board n) := ∑ x, C x

def fits (b : Bool) (i : Fin 3) (s : S) : Prop :=
  if b then s.2 ≠ i else s.1 ≠ i
def label (b : Bool) (i : Fin 3) : L := .inl (b,i)
def covers (l : L) (s : S) : Prop :=
  match l with
  | .inl (b,i) => fits b i s
  | .inr i => s.1 ≠ i ∧ s.2 ≠ i
def endsAt (l : L) (b : Bool) : Prop :=
  match l with
  | .inl (a,_) => a = b
  | .inr _ => True

def priv (s : S) : L :=
  .inr (if s.1 ≠ 0 ∧ s.2 ≠ 0 then 0 else
        if s.1 ≠ 1 ∧ s.2 ≠ 1 then 1 else 2)

theorem priv_covers (s : S) : covers (priv s) s := by
  simp only [priv,covers]
  split_ifs <;> omega
theorem priv_ends (s : S) (b : Bool) : endsAt (priv s) b := trivial
theorem label_covers (b : Bool) (i : Fin 3) (s : S) :
    covers (label b i) s ↔ fits b i s := Iff.rfl
theorem label_ends (b : Bool) (i : Fin 3) : endsAt (label b i) b := rfl
theorem miss {l m : L} (a : endsAt l false) (b : endsAt m true) :
    ∃ s, ¬ covers l s ∧ ¬ covers m s := by
  rcases l with ⟨x,i⟩|i <;> rcases m with ⟨y,j⟩|j <;>
    refine ⟨(i,j), ?_⟩ <;> simp [endsAt] at a b <;> simp [covers, fits, *]

def order (n : ℕ) := 9 * (n+1) + 11
def cap (n : ℕ) := 8 * 2^n + 9 * (n+1) + 30

theorem graph_order (n : ℕ) : Fintype.card (V n) = order n := by
  simp [V, L, S, order]; omega



inductive Adj : V n → V n → Prop
 | bottom (s t : S) (ne : s ≠ t) : Adj (src s) (src t)
 | top (b c : Bool) (ne : b ≠ c) : Adj (goal b) (goal c)
 | side (i : Fin (n+1)) (l m : L) (ne : l ≠ m) : Adj (site i l) (site i m)
 | start (s : S) (l : L) (h : covers l s) : Adj (src s) (site 0 l)
 | ret (s : S) (l : L) (h : covers l s) : Adj (site 0 l) (src s)
 | up (i j : Fin (n+1)) (l : L) (h : i.val + 1 = j.val) : Adj (site i l) (site j l)
 | down (i j : Fin (n+1)) (l : L) (h : i.val + 1 = j.val) : Adj (site j l) (site i l)
 | finish (l : L) (b : Bool) (h : endsAt l b) : Adj (site (Fin.last n) l) (goal b)
 | back (l : L) (b : Bool) (h : endsAt l b) : Adj (goal b) (site (Fin.last n) l)

inductive Can : Board n → V n → Prop
 | here {C : Board n} {v : V n} (h : 1 ≤ C v) : Can C v
 | join {A B C : Board n} {x y : V n} (e : Adj x y) (le : A+B ≤ C)
        (a : Can A x) (b : Can B x) : Can C y

theorem Adj.ne {x y : V n} (h : Adj x y) : x ≠ y := by
  cases h <;> simp [src, site, goal, Fin.ext_iff] at * <;> omega
theorem Adj.symm {x y : V n} (h : Adj x y) : Adj y x := by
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
end GP
