import ParityBondBound
import ParityBondGrid
import ParityLiftNorm
import JetRefineScales
/-!
# Single-cut transfer bound at every position on the actual ladder
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block YMCS.Degrees YMCS.SeriesGradient Retained
open Torus.WilsonLoop.Marked YMCS.AbsoluteComposition
variable (i j : Fin (A.h.n+1))
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (wide : 2 * radialCost S.setup ≤ stop L g v)

lemma direction_pull {X : Locations 2} {z : ℝ} {f g : Frame r X z} (e : f = g) (B : g.Tangent) :
    ‖Retained.direction S.setup.t (Frame.pullTangent e B)‖ =
    ‖Retained.direction S.setup.t B‖ := by subst g; rfl

include wide in
lemma wide_at : 2 * radialCost S.setup ≤ (t.edge i).w.F := by
  have e := wide
  rw [← A.endpt,t.output] at e
  have k := e.trans (t.lower le_rfl i.isLt)
  rwa [← t.after i] at k

include wide in
theorem pair_update_bound (n : i.val+1 = j.val) (B : (t.edge j).first.Tangent) :
    let C := Frame.pullTangent (t.join i j n) B
    |A.pairAt t ht q j B - A.pairAt t ht q i (lowLift (t.edge i).w.D C)| ≤
      pairConstant r * (A.h.x i^6 * Real.exp (-(r.c*A.h.x i))) *
        ‖Retained.direction S.setup.t B‖^2 := by
  have k := t.paired_input ht (A.paired_start t) q i
  dsimp only
  unfold pairAt gaussState
  rw [t.gap_next ht q i j n,t.ratio_eq,← direction_pull (t.join i j n) B]
  exact (t.edge i).step_bound (t.pairCores q i) ht (t.onInput i)
    (A.gaussState t ht q i) (q i).realPair k (t.priorBond i) (A.quadratic_states t ht q i)
    (A.wide_at t i wide) _

#print axioms direction_pull
#print axioms wide_at
#print axioms pair_update_bound
end Aligned
end YMCS.Torus.ParityClover.Grid
end
