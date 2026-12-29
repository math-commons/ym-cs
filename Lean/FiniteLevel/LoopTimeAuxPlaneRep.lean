import LoopTimeAuxCircuitBound
/-!
# The padded Wilson operator has the same thermal law with a scalar factor two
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

def planeWeight (X : Links N) := sheet (Plane.B X) (Plane.C X)

lemma planeCont : Continuous (planeWeight (N:=N)) := by
  have a := A_cont (N:=N) 0
  have d := A_cont (N:=N) 1
  apply sheet_cont.comp (f:=fun X => (Plane.B X,Plane.C X))
  refine Continuous.prodMk ?_ ?_
  · exact continuous_const.sub ((continuous_const (y := (1/2:ℝ))).smul
      (((a.add a.matrix_conjTranspose).add d).add d.matrix_conjTranspose))
  exact ((continuous_const (y := -Complex.I/2)).smul (a.sub a.matrix_conjTranspose)).sub
    ((continuous_const (y := (1/2:ℂ))).smul (d.sub d.matrix_conjTranspose))

lemma planePSD (X : Links N) : (Plane.B X).PosSemidef :=
  LatticeTrace.positive _ _ (-1) (spatial X 0) (spatial X 1) le_rfl

lemma even_row : Even (Fintype.card (Row N)) := by
  rw [Fintype.card_prod]
  exact (show Even (Fintype.card Color) by rw [Fintype.card_fin];exact even_two).mul_right _

lemma padded_rep :
    Representation e (fun U => 2 * (dirac U).det)
      (fun g => spinLink (colour g⁻¹)) planeWeight := by
  refine ⟨spin_rotation,planeCont,fun X => sheet_positive _ (planePSD X),fun U => ?_⟩
  rw [← det_submatrix_equiv_self (pack e),identifies]
  have b (t : T n) := LatticeTrace.temporal (fun x => (line e U t x).val)
    (fun x => colour_data (line e U t x))
  simp only [inv_inv]
  exact free_identity _ _ _ even_row (fun t => (b t).1) (fun t => (b t).2.1)
    (fun t => (b t).2.2) (fun t => planePSD _)

end Aux
end Charge

#print axioms Charge.Aux.planeCont
#print axioms Charge.Aux.planePSD
#print axioms Charge.Aux.even_row
#print axioms Charge.Aux.padded_rep

end YMCS.Torus.WilsonLoop.Time
