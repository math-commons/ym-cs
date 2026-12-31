import ParityRootPair
import ParitySignCost
/-!
# The four quadratic tests on the same signed history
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

def phaseRate (r : Rule S.setup) (γ D F : ℝ) := rowBound r γ D / F^2

lemma phaseRate_pos (r : Rule S.setup) (γ D : ℝ) {F : ℝ} (h : 0 < F) :
    0 < phaseRate r γ D F := div_pos row_pos (pow_pos h _)

include s in
theorem phase_small :
    Signs.Small (A.phaseDifference t ht q i) (phaseRate r γ D (t.edge i).w.F) := by
  obtain ⟨F,e⟩ := A.phase_high t ht q i
  rw [funext e]
  exact Phase.small (t.edge i) (t.pairCores q i) s F

include s in
theorem mark_tests :
    Signs.Test (t.signed q i).X (Phase.testCost S.setup D r.K (A.h.x i)) ∧
    Signs.Test (t.signed q i).Y (Phase.testCost S.setup D r.K (A.h.x i)) ∧
    Signs.Test (t.signed q i).XY (Phase.testCost S.setup D r.budget (A.h.x i)) := by
  rw [t.ratio_eq]
  exact ⟨Phase.single (t.edge i) (t.pairCores q i) s (t.onInput i) 0,
    Phase.single (t.edge i) (t.pairCores q i) s (t.onInput i) 1,
    Phase.connected (t.edge i) (t.pairCores q i) s (t.priorBond i)⟩

include wide k m kd s in
theorem pair_test :
    Signs.Test (A.centeredFree t ht q i).XY (Phase.testCost S.setup D r.budget (A.h.x i) +
      pairPrice r d D / (A.h.x i)^d) := by
  have p := t.xpos i
  have e : running (L:=L) (separationIndex v l u) g ≤ A.h.x i := by
    rw [t.ratio_eq,Layer.x]
    exact le_mul_of_one_le_right (t.edge i).w.hz.le (r.threshold_one.trans (t.edge i).w.floor)
  have f : Signs.Test (A.pairDefect t ht q i) (pairPrice r d D / (A.h.x i)^d) := by
    refine ⟨A.defect_quad t ht q i,fun Y => ?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos p _),mul_comm]
    apply (mul_le_mul_iff_right₀ p).mp
    rw [← mul_assoc,← pow_succ']
    refine (A.pair_noise t ht q i wide k m kd s.pos s.plain Y).trans ?_
    rw [← mul_assoc,mul_comm (A.h.x i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
      (pairPrice_nn r d D)) (sq_nonneg _)
  have j := ((A.mark_tests t q i s).2.2).sub f
  simpa only [pairDefect,sub_sub_cancel] using j

#print axioms phase_small
#print axioms mark_tests
#print axioms pair_test
end Aligned
end YMCS.Torus.ParityClover.Grid
end
