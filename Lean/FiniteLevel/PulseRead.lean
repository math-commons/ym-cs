import PulseRaw
/-!
# Integrating the exceptional step at the seam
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

namespace Pulse
open Charge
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

lemma one_step (a : Continuous Q) (d : Continuous α) (u : Continuous f) (n : ℕ) :
    (∫ g, f g * (∫ x, trace (circle 1 α Q g x * S) ∂(iid μ (n+1))) ∂ν) =
      trace (Charge.seam μ ν α Q f * (Charge.step μ α Q 1)^n * S) := by
  let C := (Charge.step μ α Q 1)^n
  rw [Matrix.mul_assoc,Charge.seam,← right ν (C*S) (seam_cont μ d a u),Strip.mean_trace
    (intm _ ((seam_cont μ d a u).matrix_mul (continuous_const (y:=C*S))))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have b := circle_cont (n:=n) 1 a α g
  dsimp only
  rw [← Strip.mean_trace (intm _ (b.matrix_mul continuous_const)),right _ S b,
    circle_average μ 1 a,Charge.chain,one_mul,mul_one,smul_mul_assoc,trace_smul,smul_eq_mul]
  simp only [C,Matrix.mul_assoc]

#print axioms one_step

end Pulse
end YMCS.Torus.WilsonLoop.Time
