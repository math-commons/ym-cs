import ParityLiftUpdate
import ParityLiftIteration
import ParityBondHistory
/-!
# Uniform real-pair discrepancy on arbitrary retained fields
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

def pairBudget (r : Rule S.setup) (d : ℕ) :=
  2*pairConstant r*Scales.price r.c (d+6)

lemma pairBudget_pos (r : Rule S.setup) (d : ℕ) : 0 < pairBudget r d := by
  have := r.decay
  have := pairConstant_pos r
  unfold pairBudget Scales.price
  positivity

variable {K : ℝ} (k : 0 ≤ K) (m : BoundedLift l τ K)
    {d : ℕ} (kd : 2*K^2 ≤ (2:ℝ)^d)

include wide k m kd in
theorem pair_bound (B : (t.edge i).first.Tangent) :
    A.h.x i ^ d * |A.pairAt t ht q i B| ≤
      pairBudget r d * ‖Retained.direction S.setup.t B‖^2 := by
  induction i using Fin.induction with
  | zero =>
    rw [A.pair_start,abs_zero,mul_zero]
    exact mul_nonneg (pairBudget_pos r d).le (sq_nonneg _)
  | succ i ih =>
    let C := Frame.pullTangent (t.join i.castSucc i.succ rfl) B
    have h := A.h.physical.steps
    have e := norm_lift k m (t.edge i.castSucc) C
    have b : ‖Retained.direction S.setup.t C‖ = ‖Retained.direction S.setup.t B‖ :=
      direction_pull _ _
    have e' := e.trans_eq (congrArg (K * ·) b)
    exact absorb_lift r.decay (pairConstant_pos _).le kd (h.nn _ i.succ.isLt.le)
      (h.gap i.val i.castSucc.isLt) (norm_nonneg _) e'
      (ih (lowLift (t.edge i.castSucc).w.D C))
      (A.pair_update_bound t ht q i.castSucc i.succ wide rfl B)

include wide k m kd in
theorem pair_angular_bound (Y : t.High i) :
    A.h.x i ^ d * |(t.signed q i).XY Y - (A.centeredFree t ht q i).XY Y| ≤
      pairBudget r d * ‖Retained.direction S.setup.t
        ((t.edge i).high (t.pairCores q i) Y)‖^2 := by
  rw [A.pair_high]
  exact A.pair_bound t ht q i wide k m kd _

#print axioms pairBudget_pos
#print axioms pair_bound
#print axioms pair_angular_bound
end Aligned
end YMCS.Torus.ParityClover.Grid
end
