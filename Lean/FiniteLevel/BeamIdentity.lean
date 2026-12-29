import BeamPower
/-!
# The two fractions of the heat circle in the integrated endpoint trace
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

def pair (a b : ℕ) := trace (A^a * V * A^b * H)

lemma pair_eq :
    trace (Bridge.product (fun i => hit t H i * start A V p i)) =
      pair A V H (delay p t) (n+1-delay p t) := by
  rw [Bridge.product,split_hit _ _ _ _ (Fin.le_last t),early,late,Fin.val_last,
    trace_mul_comm,pair]
  have b : t.val+1-delay p t+(n-t.val) = n+1-delay p t := by
    have h := t.isLt
    unfold delay
    split <;> omega
  rw [← b,pow_add]
  simp only [Matrix.mul_assoc]

lemma pair_shift :
    trace (Bridge.product fun i =>
      before p (0:Aux.T n) V i * A * after p 0 t V H i) =
      pair A V H (delay p t) (n+1-delay p t) := by
  rw [← pair_eq,advance (hit t H) (start A V p)]
  cases p <;> simp [start,before,after,Matrix.mul_assoc]

#print axioms pair_eq
#print axioms pair_shift

end Beam
end YMCS.Torus.WilsonLoop.Time
