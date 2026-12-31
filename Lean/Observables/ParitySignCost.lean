import ParitySignGrid
/-!
# A two-power saving before physical normalization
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

def covPrice (r : Rule S.setup) (d : ℕ) (D : ℝ) :=
  12 * pairPrice r d D * rowPrice S

lemma pairPrice_nn (r : Rule S.setup) (d : ℕ) (D : ℝ) : 0 ≤ pairPrice r d D :=
  mul_nonneg (pairBudget_pos _ _).le (sq_nonneg _)

lemma covPrice_nn (r : Rule S.setup) (d : ℕ) (D : ℝ) : 0 ≤ covPrice r d D :=
  mul_nonneg (mul_nonneg (by norm_num) (pairPrice_nn _ _ _)) (rowPrice_pos S).le

include wide k m kd a high in
theorem cov_cost :
    A.h.x i ^ (d+2) * |A.pairCov t ht q i| ≤
      covPrice r d D * running (L:=L) (separationIndex v l u) g ^ 2 := by
  let z := running (L:=L) (separationIndex v l u) g
  let x := A.h.x i
  let B := pairPrice r d D * z / x^(d+1)
  have p : 0 < x := t.xpos i
  have r₀ : 0 < z := (t.edge i).w.hz
  have s : x = z * (t.edge i).w.F := t.ratio_eq i
  have e : 0 ≤ B := div_nonneg (mul_nonneg (pairPrice_nn _ _ _) r₀.le)
    (pow_nonneg p.le _)
  have f (Y : t.High i) : |A.pairDefect t ht q i Y| ≤ B * ‖Y‖^2 := by
    unfold B
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos p _),mul_comm]
    exact A.pair_noise t ht q i wide k m kd a high Y
  refine (mul_le_mul_of_nonneg_left (A.pair_covariance t ht q i e f)
    (pow_nonneg p.le (d+2))).trans_eq ?_
  change x^(d+2) * (12 * B * _) = covPrice r d D * z^2
  have := (t.edge i).w.fp
  unfold B covPrice
  rw [pow_succ x (d+1)]
  field_simp
  rw [s]
  ring

#print axioms pairPrice_nn
#print axioms covPrice_nn
#print axioms cov_cost
end Aligned
end YMCS.Torus.ParityClover.Grid
end
