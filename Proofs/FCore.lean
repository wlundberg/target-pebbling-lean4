import Miss
import Balance

/-! The depth parameter n counts edges within an interior column.
There are n+1 interior layers. Setting r=true fixes the unused bit to false. -/
namespace FP

abbrev S := TP.S
abbrev Choice := TP.Choice
abbrev fits := TP.fits

def Choices : Bool → Type
  | false => Choice
  | true => {p : Choice // p.2 p.1 = false}

instance (r : Bool) : Fintype (Choices r) := by
  cases r
  · exact inferInstanceAs (Fintype Choice)
  · exact inferInstanceAs (Fintype {p : Choice // p.2 p.1 = false})

abbrev L (r : Bool) := (Bool × Choices r) ⊕ S
abbrev V (n : ℕ) (r : Bool) := S ⊕ ((Fin (n+1) × L r) ⊕ Bool)
abbrev Board (n : ℕ) (r : Bool) := V n r → ℕ
variable {n : ℕ} {r : Bool}

abbrev src (s : S) : V n r := .inl s
abbrev site (i : Fin (n+1)) (l : L r) : V n r := .inr (.inl (i,l))
abbrev goal (b : Bool) : V n r := .inr (.inr b)
def size (C : Board n r) := ∑ x, C x

def expand : (r : Bool) → Choices r → Choice
  | false, p => p
  | true, p => p.val

def pick : (r : Bool) → Choice → Choices r
  | false, p => p
  | true, p => ⟨(p.1,fun j => if j = p.1 then false else p.2 j),by simp⟩

def label (r : Bool) (b : Bool) (p : Choice) : L r := .inl (b,pick r p)
def full (l : L r) : TP.L :=
  match l with
  | .inl (a,p) => .inl (a,expand r p)
  | .inr s => .inr s

def covers (l : L r) (s : S) : Prop := TP.covers (full l) s
def endsAt (l : L r) (b : Bool) : Prop := TP.endsAt (full l) b

theorem label_covers (r : Bool) (b : Bool) (p : Choice) (s : S) :
    covers (label r b p) s ↔ fits b p s := by
  cases r
  · rfl
  · by_cases h : s.1 = p.1 <;> simp [covers, full, label, pick, expand, TP.covers, fits, TP.fits, h]

theorem label_ends (r : Bool) (b : Bool) (p : Choice) : endsAt (label r b p) b := rfl
theorem miss {l m : L r} (a : endsAt l false) (b : endsAt m true) :
    ∃ s, ¬ covers l s ∧ ¬ covers m s := TP.miss (l := full l) (m := full m) a b

def order (n : ℕ) (r : Bool) := (if r then 36 else 60) * (n+1) + 14
def half (n : ℕ) (r : Bool) := 4 * 2^n + order n r - 1
def cap (n : ℕ) (r : Bool) := 8 * 2^n + 3 * order n r - 3

theorem graph_order (n : ℕ) (r : Bool) : Fintype.card (V n r) = order n r := by
  have count : Fintype.card (Choices r) = if r then 12 else 24 := by
    cases r
    · change Fintype.card Choice = 24
      simp [Choice,TP.Choice]
    · change Fintype.card {p : Choice // p.2 p.1 = false} = 12
      decide +kernel
  cases r <;> simp [V, L, S, TP.S, count, order] <;> omega

inductive Adj : V n r → V n r → Prop
 | bottom (s t : S) (ne : s ≠ t) : Adj (src s) (src t)
 | top (b c : Bool) (ne : b ≠ c) : Adj (goal b) (goal c)
 | side (i : Fin (n+1)) (l m : L r) (ne : l ≠ m) : Adj (site i l) (site i m)
 | start (s : S) (l : L r) (h : covers l s) : Adj (src s) (site 0 l)
 | ret (s : S) (l : L r) (h : covers l s) : Adj (site 0 l) (src s)
 | up (i j : Fin (n+1)) (l : L r) (h : i.val + 1 = j.val) : Adj (site i l) (site j l)
 | down (i j : Fin (n+1)) (l : L r) (h : i.val + 1 = j.val) : Adj (site j l) (site i l)
 | finish (l : L r) (b : Bool) (h : endsAt l b) : Adj (site (Fin.last n) l) (goal b)
 | back (l : L r) (b : Bool) (h : endsAt l b) : Adj (goal b) (site (Fin.last n) l)

inductive Can : Board n r → V n r → Prop
 | here {C : Board n r} {v : V n r} (h : 1 ≤ C v) : Can C v
 | join {A B C : Board n r} {x y : V n r} (e : Adj x y) (le : A+B ≤ C)
        (a : Can A x) (b : Can B x) : Can C y

theorem Adj.ne {x y : V n r} (h : Adj x y) : x ≠ y := by
  cases h <;> simp [src, site, goal, Fin.ext_iff] at * <;> omega
theorem Adj.symm {x y : V n r} (h : Adj x y) : Adj y x := by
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
end FP
