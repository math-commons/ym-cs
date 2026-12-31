import ParityTraceSigned
/-!
# The signed input to matching can be confined to two orders of high expansions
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

variable (d : i ≤ j)
open YMCS.Curvature.Jet.Response

variable (δ : ℝ) (a₀ : 0 ≤ δ)

variable {D₀ : ℝ} (Dpos : 0 < D₀) (high : BoundedHigh l τ D₀) (n : ℕ)


def orderWindow (b n : ℕ) :=
  ∀ j ∈ middle A.h.n w b, A.readyThrough t ht q j δ n

def comparisonCost (S : LadderScheme l τ 1) (D K g : ℝ) (b n : ℕ) :=
  ∑ j : Fin (2*b), localCost S D K g (position l j) n

include k₀ m a₀ Dpos high in
theorem local_band (hg : 0 < g) (hu : b ≤ u) (hw : b ≤ w)
    (c : A.orderWindow t ht q δ b n) :
    |A.localBand t ht q b n| ≤ comparisonCost S D₀ K g b n *
      (orderCost r * running (L:=L) (separationIndex v l u) g + δ) := by
  let y := orderCost r * running (L:=L) (separationIndex v l u) g + δ
  have h : |A.localBand t ht q b n| ≤ ∑ j ∈ middle A.h.n w b,
      localCost S D₀ K g (A.h.x j) n * y :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j a =>
      A.local_scaled t ht q j k₀ m δ a₀ Dpos high n (c j a))
  rw [middle_sum A.length hu hw] at h
  refine h.trans_eq ?_
  rw [comparisonCost,sum_mul]
  exact sum_congr rfl fun j _ => congrArg (fun x => localCost S D₀ K g x n * y)
    (A.relative hu hw hg j)

include k₀ m a₀ Dpos high in
theorem trace_control (hg : 0 < g) (hu : b ≤ u) (hw : b ≤ w)
    (c : A.orderWindow t ht q δ b n) :
    |A.traceBand t ht q b n + A.gaussianRemainder t ht q b n| ≤
      comparisonCost S D₀ K g b n * (orderCost r * running (L:=L) (separationIndex v l u) g + δ) := by
  rw [traceBand,sub_add_cancel]
  exact A.local_band t ht q k₀ m δ a₀ Dpos high n hg hu hw c

#print axioms local_band
#print axioms trace_control
end Aligned
end YMCS.Torus.ParityClover.Grid
end
