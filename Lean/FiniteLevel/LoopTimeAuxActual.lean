import LoopTimeAuxTransport
/-!
# The physical adjugate and the exact signed row change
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

variable (e : (N 2).val = n+1)

variable (x y : Base N) (p q : Bool) (s t : T n)

def reordered (U : Field N) :=
  (GaugeTime.raw (fun r => Plane.B (Plane.links e U r)) (fun r => Plane.C (Plane.links e U r))
    (fun r => colour (line e U r))).adjugate

lemma physical_matrix (U : Field N) :
    (dirac U).adjugate.submatrix (pack e) (pack e) =
    GaugeTime.change (fun r => colour (line e U r)) * GaugeTime.groupSpin (reordered e U) := by
  have u (r : T n) := LatticeTrace.temporal (fun z => (line e U r z).val)
    (fun z => colour_data (line e U r z))
  rw [← adjugate_submatrix_equiv_self,identifies]
  exact physical_adj _ _ _ even_row (fun r => (u r).1) (fun r => (u r).2.1)

def coordinate (x : Base N) (p : Bool) (s : T n) (i : Color) :
    Plane.Path N n ⊕ Plane.Path N n :=
  if p then .inl ((i,x),s) else .inr ((i,x),s)

def actualCofactor (U : Field N) (i j : Color) :=
  (dirac U).adjugate (pack e (coordinate y q t j)) (pack e (coordinate x p s i))

lemma raw_entry (U : Field N) (i j : Color) :
    GaugeTime.groupSpin (reordered e U) (coordinate y q t j) (coordinate x p s i) =
      rawCofactor e x y p q s t U i j := by
  cases p <;> cases q <;> rfl

end Aux
end Charge

#print axioms Charge.Aux.physical_matrix
#print axioms Charge.Aux.raw_entry

end YMCS.Torus.WilsonLoop.Time
