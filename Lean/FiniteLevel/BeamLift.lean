import TrackOpen
import LoopTimeAuxSince
/-!
# Repeated intertwiners preserve the temporal positions of both endpoints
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


variable [DecidableEq I] {n : ℕ}
variable (A V H : Mat I) (p : Bool) (t : Aux.T n)

variable [DecidableEq J]
open scoped Kronecker

omit [Fintype I] [Fintype J] in
lemma before_map (F : Mat I → Mat J) (a : F 1 = 1) (i : Aux.T n) :
    F (before p t V i) = before p t (F V) i := by
  cases p <;> by_cases h : i=t <;> simp [before,hit,h,a]

lemma after_map (F : Mat I → Mat J) (a : F 1 = 1) (b : ∀ U T, F (U*T) = F U * F T)
    (s i : Aux.T n) :
    F (after p s t V H i) = after p s t (F V) (F H) i := by
  unfold after hit
  rw [b]
  split_ifs <;> simp [a]

omit [Fintype I] [Fintype J] in
lemma repeat_one : repeatMat J (1:Mat I) = 1 := by
  rw [repeated_eq,one_kronecker_one]

omit [DecidableEq I] in
lemma repeat_times (U S : Mat I) : repeatMat J (U*S) = repeatMat J U * repeatMat J S := by
  rw [repeated_eq,repeated_eq,repeated_eq,← mul_kronecker_mul,Matrix.one_mul]

omit [Fintype I] [Fintype J] in
lemma inflate_one : (1:Mat I) ⊗ₖ (1:Mat J) = 1 := one_kronecker_one

omit [DecidableEq I] in
lemma inflate_times (U S : Mat I) : (U*S) ⊗ₖ (1:Mat J) =
    (U ⊗ₖ (1:Mat J)) * (S ⊗ₖ (1:Mat J)) := by
  rw [← mul_kronecker_mul,Matrix.one_mul]

#print axioms before_map
#print axioms after_map
#print axioms repeat_times
#print axioms inflate_times

end Beam
end YMCS.Torus.WilsonLoop.Time
