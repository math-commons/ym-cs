import CellLaw
import CellUnpaired
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

variable (e : (N 2).val = n+1)

def charge (β : ℝ) (j r : ℕ) (U : Field N) :=
  (polynomial β j U : ℂ) * (dirac U).det ^ r

theorem charged_identity (p : 0 ≤ β) (j : ℕ) (h : Amplifies (fun z => z^r) F) (U : Field N) :
    (model p j h).walk (links e U) (line e U) = charge β j r U := by
  unfold Open.walk
  simp_rw [model_step]
  rw [product_smul,trace_smul,product,h.product,h.read,smul_eq_mul,charge,
    trace_identity e,all_faces e]

include e in
theorem charged (p : 0 ≤ β) (j : ℕ) (h : Amplifies (fun z => z^r) F) :
    (∫ U : Field N, charge β j r U ∂prior N) =
      ∫ a : Ribbon N n, (model p j h).walk a.1 a.2 ∂law N n := by
  have q : MeasurePreserving (grouping e) (prior N) (law N n) := split_law e
  rw [← q.integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => (charged_identity e p j h U).symm)

end Plane

end Bridge

end
end YMCS.Torus
