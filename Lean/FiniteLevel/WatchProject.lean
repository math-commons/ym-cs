import WatchPanel
/-!
# Successive gauge projections collapse in a weighted transfer product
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X G : Type} [Group X] [Group G] [TopologicalSpace X] [TopologicalSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup G] [CompactSpace X] [CompactSpace G]
    [MeasurableSpace X] [MeasurableSpace G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    (μ : Measure X) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ}
variable {Q : X × G → Matrix I J ℂ} {u v : X → ℂ}

variable [μ.IsHaarMeasure] [ν.IsHaarMeasure]
variable (a : Continuous Q) (c : Covariant (up X G) Q)
include a c
omit [SecondCountableTopology X]

lemma two (l : Continuous u) (r : Continuous v) (g h : G) :
    sliceStep μ ν Q u g * sliceStep μ ν Q v h =
    sliceStep μ ν Q u (h*g) * sliceStep μ ν Q v 1 := by
  have w (x : X × G) :
      piece Q u g x * sliceStep μ ν Q v h =
      piece Q u (h*g) x * sliceStep μ ν Q v 1 := by
    rw [sliceStep,sliceStep,← left _ _ (piece_cont a r _),← left _ _ (piece_cont a r _),
      ← integral_mul_left_eq_self (fun y => piece Q u (h*g) x * piece Q v 1 y) (up X G h)]
    simp_rw [compose c u v g h]
  conv_rhs => rw [sliceStep]
  rw [sliceStep,← right _ _ (piece_cont a l _),← right _ _ (piece_cont a l _)]
  simp_rw [w]

lemma project (l : Continuous u) (r : Continuous v) (h : G) :
    observed μ ν Q u * sliceStep μ ν Q v h =
    observed μ ν Q u * sliceStep μ ν Q v 1 := by
  rw [observed,← right ν _ (step_cont μ ν a l),← right ν _ (step_cont μ ν a l),
    ← integral_mul_left_eq_self (fun g => sliceStep μ ν Q u g * sliceStep μ ν Q v 1) h]
  simp_rw [two μ ν a c l r _ h]

lemma double (l : Continuous u) (r : Continuous v) :
    observed μ ν Q u * observed μ ν Q v =
    observed μ ν Q u * sliceStep μ ν Q v 1 := by
  conv_lhs => rhs; rw [observed]
  rw [← left ν _ (step_cont μ ν a r)]
  simp_rw [project μ ν a c l r]
  simp

#print axioms two
#print axioms project
#print axioms double

end Watch
end YMCS.Torus.WilsonLoop.Time
