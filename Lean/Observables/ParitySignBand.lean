import ParitySignReduced
import ParityReleaseHistory
/-!
# Removing the pair covariance throughout the physical band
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

def reducedBand (b : ℕ) :=
  (∑ i ∈ middle A.h.n w b, A.reduced t ht q i) - A.complement t ht q b

def bandPrice (r : Rule S.setup) (d : ℕ) (D g : ℝ) (b : ℕ) :=
  covPrice r d D * (g/4)^2 / (radius l b)^(d+2)

include wide k m kd a high in
theorem pair_scaled (e : radius l b ≤ A.h.x i) :
    |A.releasedDifference t ht q i - A.reduced t ht q i| ≤
      bandPrice r d D g b * distance L (fraction (separationIndex v l u)) := by
  have h := A.cov_cost t ht q i wide k m kd a high
  have y := (geom (separationIndex v l u) hL).distance_pos
  have p := radius_pos l b
  rw [(A.reduced_eq t ht q i).2,abs_div,abs_of_pos y,bandPrice,div_le_iff₀ y,
    div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (pow_pos p _),mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le e _) (abs_nonneg _)).trans
    (h.trans_eq ?_)
  unfold running
  ring

include wide k m kd a high in
theorem pair_band (hg : 0 < g) (hu : b ≤ u) (hw : b ≤ w) :
    |A.releasedBand t ht q b - A.reducedBand t ht q b| ≤
      (2*b:ℕ) * bandPrice r d D g b * distance L (fraction (separationIndex v l u)) := by
  rw [releasedBand,reducedBand,sub_sub_sub_cancel_right,← sum_sub_distrib,
    middle_sum A.length hu hw]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g:=fun _ =>
    bandPrice r d D g b * distance L (fraction (separationIndex v l u))) ?_) ?_)
  · intro j _
    refine A.pair_scaled t ht q (A.index hu hw j) wide k m kd a high ?_
    rw [A.relative hu hw hg]
    have c : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.pos
    rw [radius,position,← one_div]
    exact div_le_div_of_nonneg_right (by
      linarith [one_le_pow₀ (n:=2*b-1-j.val) c]) (by positivity)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

#print axioms pair_scaled
#print axioms pair_band
end Aligned
end YMCS.Torus.ParityClover.Grid
end
