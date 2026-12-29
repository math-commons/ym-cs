import LoopTimeChargeShift
/-!
# Exact Haar substitution for the inverse real twist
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

variable {G : Type} [Group G] {n : ℕ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

variable [ν.IsHaarMeasure]

omit [SecondCountableTopology G] [IsProbabilityMeasure ν] in
lemma shift_integral (r : G) (B : G → (Fin (n+1) → G) → (Fin (n+1) → G) → ℂ) :
    (∫ g, ∫ h, B (r^(n+1)*g) (between h g) (twist r h (between h g)) ∂(iid ν (n+1)) ∂ν) =
      ∫ g, ∫ h, B g (twist r⁻¹ h (between h g)) (between h g) ∂(iid ν (n+1)) ∂ν := by
  conv_rhs => rw [← integral_mul_left_eq_self _ (r^(n+1))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  conv_rhs => rw [← integral_mul_left_eq_self _ (ladder r)]
  simp_rw [reverse_shift,shifted]

end Charge

#print axioms Charge.shift_integral

end YMCS.Torus.WilsonLoop.Time
