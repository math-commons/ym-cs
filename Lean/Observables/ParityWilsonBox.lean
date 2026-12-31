import ParityWilsonVariation
import JetFullBox
/-!
# The Wilson phase on the full high-field box at the first step

The observation interval can shrink with the grid. The conclusion is
an exact coefficient at every point of the box, for every finite grid.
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

def wilsonKernel (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  limUnder (𝓝[≠] 0) (Sparse.trial (observed s T) X)

theorem box_variation (bare : s.laws = Laws.start _ s.β 1)
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    Tendsto (Sparse.trial (observed s T) X) (𝓝[≠] 0) (𝓝 (sourceQuad v X).im) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  refine Sparse.full_box (TwoFields.input s.p.s₂ b v.G) v.P (BoundMarks.vacuumFactor s.p.s₂ b)
    X (BoundMarks.vacuum_bound s.p.s₂ b) row ?_ ?_ (observed s T) ?_
  · intro a j r x
    rfl
  · intro i
    simpa using h i
  intro Y hy e
  rw [observed,(measured_eq v T Y bare hy).2]
  exact read_arg (z:=exponent v Y) e

theorem kernel_eq (bare : s.laws = Laws.start _ s.β 1)
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    wilsonKernel s T X = (sourceQuad v X).im :=
  (box_variation v T X bare h).limUnder_eq

#print axioms box_variation
#print axioms kernel_eq
end YMCS.Torus.ParityClover.Bare
end
