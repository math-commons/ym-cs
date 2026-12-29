import LoopTimeChargeRecenter
/-!
# Positive type at a winding seam gives a positive boundary operator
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

lemma seam_pos (p : PositiveType f) : (seam μ ν α Q f).PosSemidef := by
  let C (x : X) (h : G) := ∫ k, f (k*h⁻¹) • (Q (α h*x) * (Q (α k*x))ᴴ) ∂ν
  have u := p.cont
  have s : Continuous C.uncurry := by
    apply smooth ν (F:=fun (b : X × G) k =>
      f (k*b.2⁻¹) • (Q (α b.2*b.1) * (Q (α k*b.1))ᴴ))
    unfold Function.uncurry
    fun_prop
  have e : (∫ x, ∫ h, C x h ∂ν ∂μ) = seam μ ν α Q f := by
    rw [integral_integral_swap (intm _ s)]
    simp_rw [show ∀ h, (∫ x, C x h ∂μ) = seam μ ν α Q f from recenter μ ν a d u]
    simp
  rw [← e]
  refine average_pos μ (smooth ν s) (fun x => ?_)
  exact gram ν (V:=fun h => Q (α h*x)) (by fun_prop) p

end Charge

#print axioms Charge.seam_pos

end YMCS.Torus.WilsonLoop.Time
