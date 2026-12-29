import LoopTimeAuxPlaneCov
/-!
# A conjugate color sector for gauge-invariant cofactor endpoints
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

def dualWire (x : Base N) (g : Line N) := ((wire x g)ᴴ)ᵀ
def coupled (x : Base N) (g : Line N) :=
  spinLink (colour g⁻¹) ⊗ₖ dualWire x g
def coupledWeight (X : Links N) := planeWeight X ⊗ₖ (1 : Mat Hub)

lemma dual_rotation (x : Base N) : Rotation _ _ (dualWire x) where
  smooth i j := ((wire_rotation x).smooth _ _).star
  cancel g h := by
    rw [dualWire,dualWire,dualWire,conjTranspose_transpose,← transpose_conjTranspose,
      conjTranspose_conjTranspose,← transpose_mul]
    have q := congrArg Matrix.conjTranspose ((wire_rotation x).cancel g h)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at q
    rw [q]

lemma dual_product (x : Base N) (g : T n → Line N) (t : T n) :
    partialProduct (fun r => dualWire x (g r)⁻¹) t =
      dualWire x (follow 1 g t * g t)⁻¹ := by
  induction t using Fin.induction with
  | zero => simp [follow_zero,partialProduct]
  | succ r h =>
    rw [first,h,follow_succ,← rep_mul (dual_rotation x),← _root_.mul_inv_rev]

lemma dual_rep (x : Base N) :
    Representation e (signal e x) (dualWire x) (fun _ => 1) := by
  refine ⟨dual_rotation x,continuous_const,fun _ => PosSemidef.one,fun U => ?_⟩
  simp only [Matrix.mul_one,Bridge.product]
  rw [dual_product,dualWire,trace_transpose,trace_conjTranspose,
    ← wire_product,wire_trace,star_add,real_trace,star_one]
  rfl

lemma coupled_rep (x : Base N) :
    Representation e (fun U => (2 * (dirac U).det) * signal e x U)
      (coupled x) coupledWeight := (padded_rep e).tensor (dual_rep e x)

lemma coupled_covariant (x : Base N) : Covariant (coupled x) coupledWeight :=
  padded_covariant.tensor (show Covariant (dualWire x) (fun _ => 1) from fun _ _ => by simp)

end Aux
end Charge

#print axioms Charge.Aux.dual_rotation
#print axioms Charge.Aux.dual_product
#print axioms Charge.Aux.dual_rep
#print axioms Charge.Aux.coupled_rep
#print axioms Charge.Aux.coupled_covariant

end YMCS.Torus.WilsonLoop.Time
