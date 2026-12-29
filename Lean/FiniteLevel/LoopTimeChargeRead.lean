import LoopTimeChargeCircle
/-!
# Charged closed walk and its integrated matrix trace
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
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [SecondCountableTopology X]
    {α : G →* X} {Q : X → Matrix I J ℂ}

variable [DecidableEq I] {n : ℕ} (S : Mat I)


variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

variable {f : G → ℂ}

lemma read (a : Continuous Q) (d : Continuous α) (u : Continuous f) (n : ℕ) :
    (∫ g, f g * (∫ x, trace (circle S α Q g x) ∂(iid μ (n+1))) ∂ν) =
      trace (seam μ ν α Q f * chain (step μ α Q 1) S n) := by
  let C := chain (step μ α Q 1) S n
  rw [seam,← right ν C (seam_cont μ d a u),Strip.mean_trace
    (intm _ ((seam_cont μ d a u).matrix_mul (continuous_const (y:=C))))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [← Strip.mean_trace (intm _ (circle_cont S a _ _)),circle_average μ S a,
    smul_mul_assoc,trace_smul,smul_eq_mul]

end Charge

#print axioms Charge.read

end YMCS.Torus.WilsonLoop.Time
