import LoopTimeAuxRelease
/-!
# Gauge-invariant emit and absorb operators for a reverse path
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

lemma emit_comm (p : Bool) (x : Base N) (g : Line N) :
    carrier x g * emitGate p x = emitGate p x * carrier x g := by
  rw [emitGate,carrier,Finset.mul_sum]
  simp only [← mul_kronecker_mul,create_cov,release_cov]
  simp only [mul_kronecker_mul,← Finset.sum_mul,inv_tensor]

lemma absorb_comm (p : Bool) (x : Base N) (g : Line N) :
    carrier x g * absorbGate p x = absorbGate p x * carrier x g := by
  have h := congrArg Matrix.conjTranspose (emit_comm p x g⁻¹)
  rw [conjTranspose_mul,conjTranspose_mul,(carrier_rotation x).inverse,inv_inv] at h
  exact h.symm

lemma carrier_rep (e : (N 2).val = n+1) (x : Base N) :
    Representation e (fun U => (2 * (dirac U).det) * signal e x U)
      (carrier x) coupledWeight := (padded_rep e).tensor (wire_rep e x)

lemma carrier_covariant (x : Base N) : Covariant (carrier x) coupledWeight :=
  padded_covariant.tensor (static_covariant x)

end Aux
end Charge

#print axioms Charge.Aux.emit_comm
#print axioms Charge.Aux.absorb_comm
#print axioms Charge.Aux.carrier_rep
#print axioms Charge.Aux.carrier_covariant

end YMCS.Torus.WilsonLoop.Time
