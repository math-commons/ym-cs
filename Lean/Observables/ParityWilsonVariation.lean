import ParityWilsonQuad
import JetLocalObservable
/-!
# The exact quadratic coefficient of the local Wilson phase

The observed phase uses three evaluations of the actual determinant.
The error is quartic in amplitude before taking the limit.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)

open Filter
open scoped Topology
theorem wilson_variation (bare : s.laws = Laws.start _ s.β 1)
    (h : Sparse.pulse S X) (small : S.card ≤ 1048576) :
    Tendsto (Sparse.trial (observed s T) X) (𝓝[≠] 0) (𝓝 (sourceQuad v X).im) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  refine Sparse.observable (TwoFields.input s.p.s₂ b v.G) v.P (BoundMarks.vacuumFactor s.p.s₂ b)
    X h (BoundMarks.vacuum_bound s.p.s₂ b) row ?_ (observed s T) ?_
  · intro a j r x
    rfl
  intro Y hy
  exact observed_eq v T Y bare hy small

#print axioms wilson_variation
end YMCS.Torus.ParityClover.Bare
end
