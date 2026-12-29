import LoopTimeAuxSingleAdd
/-!
# Bilinearity in source and sink even at adjacent dates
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

lemma read_source (U : Mat I) :
    readOp W M p s t (V+U) H = readOp W M p s t V H + readOp W M p s t U H := by
  apply single_add s
  · cases p <;> by_cases d : s=t <;> simp [tick,hit,d,Matrix.add_mul,Matrix.mul_add]
  all_goals intro i j; simp [hit,j]

lemma read_sink (U : Mat I) :
    readOp W M p s t V (H+U) = readOp W M p s t V H + readOp W M p s t V U := by
  apply single_add t
  · simp [hit,Matrix.add_mul]
  all_goals intro i j; simp [hit,j]

lemma read_delta :
    readOp W M p s t (V-1) (H-1) =
    (readOp W M p s t V H - readOp W M p s t 1 H) -
    (readOp W M p s t V 1 - readOp W M p s t 1 1) := by
  have d (A : Mat I) : readOp W M p s t (V-1) A =
      readOp W M p s t V A - readOp W M p s t 1 A := by
    rw [eq_sub_iff_add_eq,← read_source,sub_add_cancel]
  rw [← d,← d,eq_sub_iff_add_eq,← read_sink,sub_add_cancel]

lemma read_neg : readOp W M p s t (-V) (-H) = readOp W M p s t V H := by
  have r (A : Mat I) : readOp W M p s t (-V) A = -readOp W M p s t V A := by
    have u := read_source W M p s t 0 A 0
    rw [zero_add] at u
    rw [eq_neg_iff_add_eq_zero,← read_source,neg_add_cancel]
    exact add_right_cancel (u.symm.trans (zero_add _).symm)
  have u := read_sink W M p s t V 0 0
  rw [zero_add] at u
  rw [r,neg_eq_iff_add_eq_zero,← read_sink,neg_add_cancel]
  exact add_right_cancel (u.symm.trans (zero_add _).symm)

end Aux
end Charge

#print axioms Charge.Aux.read_source
#print axioms Charge.Aux.read_sink
#print axioms Charge.Aux.read_delta
#print axioms Charge.Aux.read_neg

end YMCS.Torus.WilsonLoop.Time
