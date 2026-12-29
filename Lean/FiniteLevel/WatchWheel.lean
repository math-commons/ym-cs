import WatchRows
/-!
# Mean trace formula for a full circle with varying slice tests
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

variable [DecidableEq I] {f : Fin (n+1) → X → ℂ}

omit c [μ.IsHaarMeasure] [ν.IsHaarMeasure] in
lemma marked_mean (h : ∀ i, Continuous (f i)) (g : G) :
    (∫ z, marked Q f g z ∂(iid (μ.prod ν) (n+1))) =
    sliceStep μ ν Q (f 0) g * rprod (fun i : Fin n => sliceStep μ ν Q (f i.succ) 1) :=
  put_first _ _ (piece_cont a (h 0) g)
    (Y:=fun i : Fin n => piece Q (f i.succ) 1) (fun i => piece_cont a (h i.succ) 1)

omit c [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    [CompactSpace X] [CompactSpace G] [MeasurableSpace X] [MeasurableSpace G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G] in
lemma marked_cont (h : ∀ i, Continuous (f i)) (g : G) : Continuous (marked Q f g) := by
  unfold marked
  refine ((piece_cont a (h 0) g).comp (continuous_apply 0)).matrix_mul
    (rprod_cont.comp (continuous_pi fun i => ?_))
  exact (piece_cont a (h i.succ) _).comp (continuous_apply i.succ)

lemma open_trace (h : ∀ i, Continuous (f i)) (S : Mat I) :
    trace (wheel (fun i => observed μ ν Q (f i)) * S) =
      ∫ g, ∫ z, trace (marked Q f g z * S) ∂(iid (μ.prod ν) (n+1)) ∂ν := by
  let R := rprod (fun i : Fin n => sliceStep μ ν Q (f i.succ) 1)
  have y := (step_cont μ ν a (h 0)).matrix_mul (continuous_const (y:=R))
  rw [cycle μ ν a c h,← right _ _ y,
    Strip.mean_trace (intm _ (y.matrix_mul (continuous_const (y:=S))))]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only
  have u := marked_cont a h g
  rw [← Strip.mean_trace (intm _ (u.matrix_mul continuous_const)),right _ _ u,marked_mean μ ν a h]

#print axioms marked_mean
#print axioms marked_cont
#print axioms open_trace

end Watch
end YMCS.Torus.WilsonLoop.Time
