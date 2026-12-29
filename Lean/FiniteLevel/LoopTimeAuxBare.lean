import LoopTimeAuxRotation
/-!
# The free auxiliary trace is always twice the physical Wilson determinant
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

open WilsonSlice
variable (B C W : T n → Mat I)
theorem free_identity (e : Even (Fintype.card I)) (d : ∀ t, (W t).det=1)
    (l : ∀ t, (W t)ᴴ * W t = 1) (r : ∀ t, W t * (W t)ᴴ = 1)
    (h : ∀ t, (B t).PosSemidef) :
    trace (partialProduct (fun t => spinLink (W t) * sheet (B t) (C t)) (Fin.last n)) =
      2 * (GaugeTime.dirac B C W).det := by
  have y := read_free B C W e d r h
  rw [GaugeTime.raw_det B C W e d l]
  simpa only [readFree,lineTrace,Pi.zero_apply,bare_step] using y

end Aux
end Charge

#print axioms Charge.Aux.free_identity

end YMCS.Torus.WilsonLoop.Time
