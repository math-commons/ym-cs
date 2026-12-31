import ParitySignProduct
import ParitySignJet
import ParityFlowRow
import ParityFlowAmounts
/-!
# The phase row and the actual transported discrepancy at a single site pair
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

def rowPrice (S : LadderScheme l τ 1) := 2 / (24*S.setup.ε)^2

lemma rowPrice_pos (S : LadderScheme l τ 1) : 0 < rowPrice S := by
  have := S.setup.room.scale
  unfold rowPrice
  positivity

theorem actual_rows (j : Free l (t.edge i).w.M) :
    (∑ k, |Flow.scalar (t.system i) (t.pairCores q i) j k|) ≤
      rowPrice S / (t.edge i).w.F := by
  obtain ⟨c⟩ := t.expansions
  have e := (Flow.bounds (s:=t.system i) (c i) (t.pairCores q i) j).1
  rw [le_div_iff₀ (t.edge i).w.fp,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (t.edge i).w.fp.le) e
  apply sum_le_sum
  intro k _
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg (Slice.rate_pos _).le dist_nonneg))

def defectPoly (z : Space2 l (t.edge i).w.M) := A.pairDefect t ht q i z.ofLp

theorem defect_quad : QuadPoly (A.defectPoly t ht q i) := by
  unfold defectPoly pairDefect
  simp_rw [A.pair_high]
  exact (t.edge i).gap_high_poly (A.gaussState t ht q i) (t.priorBond i)
    (A.quadratic_states t ht q i) _ (t.pairCores q i)

def pairCov := cov (t.standard i) (t.signed q i).H (A.pairDefect t ht q i)

theorem pair_covariance {B : ℝ} (b : 0 ≤ B)
    (bound : ∀ Y : t.High i, |A.pairDefect t ht q i Y| ≤ B * ‖Y‖^2) :
    |A.pairCov t ht q i| ≤ 12 * B * (rowPrice S / (t.edge i).w.F) := by
  have e := A.defect_quad t ht q i
  exact Signs.product_bound (div_pos (rowPrice_pos S) (t.edge i).w.fp)
    (A.actual_rows t q i) e.1 e.2 (fun z => bound z.ofLp) b

#print axioms rowPrice_pos
#print axioms actual_rows
#print axioms defect_quad
#print axioms pair_covariance
end Aligned
end YMCS.Torus.ParityClover.Grid
end
