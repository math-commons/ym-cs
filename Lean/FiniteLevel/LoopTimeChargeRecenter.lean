import LoopTimeChargeGram
/-!
# A second Haar average leaves the twisted boundary insertion unchanged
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

variable {X G : Type} [Group X] [Group G]
    [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {α : G →* X} {Q : X → Matrix I J ℂ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

variable [SecondCountableTopology X] [ν.IsMulRightInvariant] {f : G → ℂ}
variable (a : Continuous Q) (d : Continuous α)
include a d

omit [SecondCountableTopology X] in
lemma recenter (u : Continuous f) (h : G) :
    (∫ x, ∫ k, f (k*h⁻¹) • (Q (α h*x) * (Q (α k*x))ᴴ) ∂ν ∂μ) = seam μ ν α Q f := by
  rw [integral_integral_swap]
  · rw [← integral_mul_right_eq_self (fun k => ∫ x,
      f (k*h⁻¹) • (Q (α h*x) * (Q (α k*x))ᴴ) ∂μ) h, seam]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    rw [step,← integral_mul_left_eq_self (panel α Q g) (α h),← integral_smul]
    simp only [mul_inv_cancel,mul_one,panel,map_mul,mul_assoc]
  · apply intm
    unfold Function.uncurry
    fun_prop

end Charge

#print axioms Charge.recenter

end YMCS.Torus.WilsonLoop.Time
