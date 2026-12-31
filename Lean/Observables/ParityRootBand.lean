import ParityRootSplit
import ParitySignBand
/-!
# The phase correction vanishes after normalization on every fixed band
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

def mixedBand (b : ℕ) :=
  (∑ i ∈ middle A.h.n w b, A.mixedValue t ht q i) - A.complement t ht q b

def phaseBandPrice (r : Rule S.setup) (d : ℕ) (γ D g : ℝ) (b : ℕ) :=
  ∑ j : Fin (2*b), phasePrice r d γ D (position l j) * (g/4)^2

include wide k m kd s in
theorem phase_scaled :
    |A.reduced t ht q i - A.mixedValue t ht q i| ≤
      phasePrice r d γ D (A.h.x i) * (g/4)^2 * distance L (fraction (separationIndex v l u)) := by
  have e := (A.phase_reduction t ht q i wide k m kd s).2
  have y := (geom (separationIndex v l u) hL).distance_pos
  rw [e,abs_div,abs_of_pos y,div_le_iff₀ y]
  refine (A.phase_cost t ht q i wide k m kd s).trans_eq ?_
  unfold running
  ring

include wide k m kd s in
theorem phase_band (hg : 0 < g) (hu : b ≤ u) (hw : b ≤ w) :
    |A.reducedBand t ht q b - A.mixedBand t ht q b| ≤
      phaseBandPrice r d γ D g b * distance L (fraction (separationIndex v l u)) := by
  rw [reducedBand,mixedBand,sub_sub_sub_cancel_right,← sum_sub_distrib,
    middle_sum A.length hu hw,phaseBandPrice,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have e := A.phase_scaled t ht q (A.index hu hw j) wide k m kd s
  rw [A.relative hu hw hg] at e
  exact e

#print axioms phase_scaled
#print axioms phase_band
end Aligned
end YMCS.Torus.ParityClover.Grid
end
