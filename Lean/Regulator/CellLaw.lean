import CellHaarPlane
import CellLimits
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

namespace Plane
open WilsonSlice
variable {N : Shape} {n : ℕ}

open Vacuum.Forest.Coupling Vacuum.Forest Vacuum.Comparison
variable (e : (N 2).val = n+1) {β : ℝ} {F : AllMat (Row N) → Mat J}

def grouping : Field N ≃ᵐ Ribbon N n where
  toFun := slices e
  invFun := assemble e
  left_inv := rebuild e
  right_inv := restore e
  measurable_toFun := (slices_cont e).measurable
  measurable_invFun := (assemble_cont e).measurable

theorem original (p : 0 ≤ β) (j : ℕ) (k : ℤ) (h : Copies k.natAbs F) (f : Test N) :
    (raw β k j f : ℂ) =
      ∫ a : Ribbon N n, (model p j h).walk a.1 a.2 * (f.w (assemble e a) : ℂ) ∂law N n := by
  have q : MeasurePreserving (grouping e) (prior N) (law N n) := split_law e
  rw [raw,← integral_complex_ofReal,← q.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change (↑(regulated β j k U * f.w U) : ℂ) = (model p j h).walk (links e U) (line e U) *
    (f.w (assemble e (slices e U)) : ℂ)
  rw [rebuild,model_identity,Complex.ofReal_mul]

end Plane

end Bridge

end
end YMCS.Torus
