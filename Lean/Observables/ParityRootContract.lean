import ParityRootTests
import ParityMatrixRead
/-!
# A bound for the total response to the phase discrepancy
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
variable {K : ℝ} (k : 0 ≤ K) (m : BoundedLift l τ K)
    {d : ℕ} (kd : 2*K^2 ≤ (2:ℝ)^d)
    {D : ℝ} (a : 0 < D) (high : BoundedHigh l τ D)
open PairStep.Inherited YMCS.Curvature.Jet.Response
open Carry.Phase
variable {γ : ℝ} (s : Spatial S.setup γ D)

def phaseResponse :=
  third (t.standard i) (A.phaseDifference t ht q i) (t.signed q i).X (t.signed q i).Y +
    cov (t.standard i) (A.phaseDifference t ht q i) (A.centeredFree t ht q i).XY

def phasePrice (r : Rule S.setup) (d : ℕ) (γ D x : ℝ) :=
  (48 * (Phase.testCost S.setup D r.K x)^2 +
    6 * (Phase.testCost S.setup D r.budget x + pairPrice r d D / x^d)) *
      rowBound r γ D / x^2

include wide k m kd s in
theorem phase_cost :
    |A.phaseResponse t ht q i| ≤ phasePrice r d γ D (A.h.x i) *
      running (L:=L) (separationIndex v l u) g ^ 2 := by
  have y := t.xpos i
  have p : 0 < S.setup.t := (has_gate (t.system i).move).pos
  have a : 0 < highConstant S.setup D := by
    have := s.pos
    unfold highConstant
    positivity
  have f : 0 < Phase.testCost S.setup D r.K (A.h.x i) :=
    mul_pos (mul_pos (pow_pos a _) r.K_pos) (pow_pos y _)
  have b : 0 ≤ Phase.testCost S.setup D r.budget (A.h.x i) +
      pairPrice r d D / A.h.x i ^ d :=
    add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) r.budget_pos.le) (pow_nonneg y.le _))
      (div_nonneg (pairPrice_nn _ _ _) (pow_nonneg y.le _))
  obtain ⟨h,j,_⟩ := A.mark_tests t q i s
  refine ((A.phase_small t ht q i s).cost (phaseRate_pos r γ D (t.edge i).w.fp) f b h j
    (A.pair_test t ht q i wide k m kd s)).trans_eq ?_
  let z := running (L:=L) (separationIndex v l u) g
  have u₀ : 0 < z := (t.edge i).w.hz
  have u₁ := (t.edge i).w.fp
  have e : A.h.x i = z * (t.edge i).w.F := t.ratio_eq i
  unfold phasePrice phaseRate
  rw [e]
  change _ = _ * z^2
  field_simp

#print axioms phase_cost
end Aligned
end YMCS.Torus.ParityClover.Grid
end
