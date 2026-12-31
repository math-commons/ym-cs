import ParityDriftSingle
import ParityMixedHistory
import ParityPhaseHistory
import ParityLiftUpdate
/-!
# The local estimate on every cut of the same aligned history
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
variable (k : Option (Fin 2))
open YMCS.Curvature.Jet
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (wide : 2 * radialCost S.setup ≤ stop L g v)
variable {K : ℝ} (k₀ : 0 ≤ K) (m : BoundedLift l τ K)
    {γ D : ℝ} (s : Phase.Spatial S.setup γ D)
    (shared : t.SharedReadings q) (a : Fin 2)

include wide k₀ m s shared in
theorem drift_step (B : (t.edge i).last.Tangent) :
    |A.mixedTerm t ht q i (some a) B| ≤
      driftCost r γ D K * (running (L:=L) (separationIndex v l u) g * A.h.x i^2) *
        ‖Retained.direction S.setup.t B‖^2 := by
  obtain ⟨F,c⟩ := A.phase_history t ht q i
  have h := (t.edge i).fresh_single (t.pairCores q i) ht (t.onInput i)
    (A.gaussState t ht q i) (t.paired_input ht (A.paired_start t) q i) (t.priorBond i)
    (q i) (shared i) F c (A.quadratic_states t ht q i) a s k₀ m (A.wide_at t i wide) B
  rw [t.ratio_eq]
  have d : (t.edge i).w.x ^ 3 / (t.edge i).w.F =
      running (L:=L) (separationIndex v l u) g * (t.edge i).w.x ^ 2 := by
    have g₀ := (t.edge i).w.fp
    unfold Layer.x
    field_simp
  rw [d] at h
  exact h

#print axioms drift_step
end Aligned
end YMCS.Torus.ParityClover.Grid
end
