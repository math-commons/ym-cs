import LoopTimeChargeAdmit
/-!
# The untouched spatial and determinant weights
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

def frozen (β : ℝ) (j k : ℕ) (x : Rows (Links N) n) (v : Rows (Line N) n) :=
  (∏ t, (area β j (x t) : ℂ)) *
  (trace (Bridge.product (fun t => turn (colour (v t)) * Plane.M (x t)))) ^ k

lemma frozen_det (e : (N 2).val = n+1) (β : ℝ) (j k : ℕ) (U : Field N) :
    frozen β j k (Plane.links e U) (line e U) =
      (∏ t, (area β j (Plane.links e U t) : ℂ)) * (dirac U).det ^ k :=
  by rw [frozen,trace_identity e]; rfl

variable {F : AllMat (Row N) → Mat J} (p : 0 ≤ β)

lemma frozen_spin (j : ℕ) (h : Amplifies (fun z => z^k) F)
    (x : Rows (Links N) n) (v : Rows (Line N) n) :
    spin (fun u : Line N => F (turn (colour u⁻¹))) (model p j h).M x v =
      frozen β j k x v := by
  simp only [spin,inv_inv,model,mul_smul_comm,← h.send]
  rw [product_smul,trace_smul,smul_eq_mul,Bridge.product,h.product,h.read]
  rfl

include p in
lemma frozen_cont (j k : ℕ) : Continuous (fun z : Ribbon N n => frozen β j k z.1 z.2) := by
  obtain ⟨J,t,d,_,F,h,_⟩ := unpaired (filled (Row N)) k
  simp_rw [← frozen_spin p j h]
  exact spin_cont (h.rotation rotation_fock) (model p j h).m

end Charge

#print axioms Charge.frozen_det
#print axioms Charge.frozen_spin
#print axioms Charge.frozen_cont

end YMCS.Torus.WilsonLoop.Time
