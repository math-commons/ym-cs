import LoopTimeSampling
/-!
# The Euclidean Wilson algebra of nonnegative-time histories
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal
open Grid (Data)

structure History where
  word : Tape ℝ
  forward : ∀ x ∈ word, 0 ≤ x.1

namespace History

def empty : History := ⟨[],by simp⟩

def mark (i : ℕ) (x : History) : History :=
  ⟨put i x.word,by
    intro p h
    rcases List.mem_cons.mp h with rfl|t
    · exact le_rfl
    exact x.forward p t⟩

def later (t : ℝ≥0) (x : History) : History :=
  ⟨move (t:ℝ) x.word,by
    intro y h
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    exact add_nonneg (x.forward p m) t.2⟩

@[simp] lemma later_zero (x : History) : later 0 x = x := by
  cases x
  simp [later]

@[simp] lemma later_empty (t : ℝ≥0) : later t empty = empty := rfl

lemma later_add (s t : ℝ≥0) (x : History) : later (s+t) x = later s (later t x) := by
  simp only [later,NNReal.coe_add,move_move,add_comm (t:ℝ)]

end History

def overlap (S : Data) (x y : History) := S (reverse x.word ++ y.word)

open History

/-- Algebraic data for time-zero Wilson insertions and positive time shifts.
The first argument of overlap is the conjugate-linear one. -/
structure Euclidean (S : Data) : Prop where
  bound : ∀ w, ‖S w‖ ≤ 1
  unit : S [] = 1
  perm : ∀ {x y : Tape ℝ}, x.Perm y → S x = S y
  stationary : ∀ w t, S (move t w) = S w
  regular : ∀ w, ContinuousAt (fun r : ℝ → ℝ => S (retime r w)) id
  positive : ∀ {ι : Type} [Fintype ι] (W : ι → History),
    LinkRP.formPositive (fun i j => overlap S (W j) (W i))
  contract : ∀ (p : ℕ) {ι : Type} [Fintype ι] (W : ι → History),
    LinkRP.formPositive (fun i j =>
      overlap S (W j) (W i) - overlap S (mark p (W j)) (mark p (W i)))

namespace Euclidean
variable {S : Data} (a : Euclidean S)
include a

lemma hermitian (x y : History) : overlap S x y = conj (overlap S y x) :=
  LinkRP.adjoint_entry (a.positive ![x,y]) 0 1

lemma balanced (s t : ℝ≥0) (x y : History) :
    overlap S (later s x) (later t y) = overlap S x (later (s+t) y) := by
  simp only [overlap,later]
  rw [← a.stationary _ s,reverse_move,move_append,move_move,move_move,
    neg_add_cancel,move_zero,NNReal.coe_add,add_comm (t:ℝ)]

lemma symmetric (p : ℕ) (x y : History) :
    overlap S (mark p x) y = overlap S x (mark p y) := by
  simp only [overlap,History.mark,put,reverse,retime_cons,neg_zero,List.cons_append]
  exact a.perm (List.perm_middle.symm)

lemma swap (i j : ℕ) (x y : History) :
    overlap S x (mark i (mark j y)) = overlap S x (mark j (mark i y)) :=
  a.perm ((List.Perm.swap _ _ _).append_left _)
end Euclidean

#print axioms History.later_zero
#print axioms History.later_empty
#print axioms History.later_add
#print axioms Euclidean.hermitian
#print axioms Euclidean.balanced
#print axioms Euclidean.symmetric
#print axioms Euclidean.swap

end YMCS.Torus.WilsonLoop.Time
