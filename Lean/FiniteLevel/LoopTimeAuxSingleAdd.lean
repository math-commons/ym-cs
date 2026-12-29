import LoopTimeAuxGateNorm
/-!
# A product trace is linear in any one isolated insertion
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

variable (W M : T n → Mat I) (p : Bool) (s t : T n) (V H : Mat I)

def hit (s : T n) (V : Mat I) (r : T n) := if r = s then V else 1

def tick (p : Bool) (W M V : Mat I) := if p then W*M*V else W*V*M

def readOp := trace (Bridge.product fun r => hit t H r * tick p (W r) (M r) (hit s V r))

omit [DecidableEq I] in
lemma single_add {A B C : T n → Mat I} (h : C s=A s+B s)
    (a : ∀ r, r≠s → C r=A r) (b : ∀ r, r≠s → C r=B r) :
    trace (Bridge.product C) = trace (Bridge.product A) + trace (Bridge.product B) := by
  have d (t : T n) :
      (s ≤ t → partialProduct C t = partialProduct A t + partialProduct B t) ∧
      (t < s → partialProduct C t = partialProduct A t ∧ partialProduct C t = partialProduct B t) := by
    induction t using Fin.induction with
    | zero =>
      constructor
      · intro p
        have z := le_antisymm p (Fin.zero_le _)
        subst s
        exact h
      exact fun e => ⟨a _ e.ne,b _ e.ne⟩
    | succ i ih =>
      simp only [first]
      rcases lt_trichotomy i.succ s with e|e|e
      · have y := ih.2 (lt_trans Fin.castSucc_lt_succ e)
        simp [e.not_ge,← a _ e.ne,← b _ e.ne,← y.1,← y.2]
      · subst s
        have y := ih.2 Fin.castSucc_lt_succ
        simp [h,Matrix.add_mul,← y.1,← y.2]
      have y := ih.1 (by simpa [Fin.le_def,Fin.lt_def] using e)
      simp [e.not_gt,y,Matrix.mul_add,← a _ e.ne',← b _ e.ne']
  rw [Bridge.product,(d _).1 (Fin.le_last _),trace_add]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.single_add

end YMCS.Torus.WilsonLoop.Time
