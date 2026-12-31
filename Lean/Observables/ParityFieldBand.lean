import ParityFieldTrace
/-!
# After the second lag the only residual sum is Gaussian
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
variable {p : ℕ} (kp : 2 * K^2 ≤ (2:ℝ)^p)

variable (r₀ n : ℕ) (δ : ℝ) (d₀ : 0 ≤ δ)
open Passage


def freeRemainder (b n r₀ : ℕ) :=
  A.gaussianRemainder t ht q b n + ∑ j ∈ middle A.h.n w b, A.extraValue t ht q j r₀ n

def priceWindow (γ D K : ℝ) (p b n r₀ : ℕ) (δ : ℝ) :=
  ∀ j ∈ middle A.h.n w b, A.onlyPrices t j γ D K p r₀ n δ

include wide k₀ m s shared kp d₀ in
theorem free_band (hg : 0 < g) (hu : b ≤ u) (hw : b ≤ w)
    (c : A.priceWindow t γ D K p b n r₀ δ) :
    |A.traceBand t ht q b n + A.freeRemainder t ht q b n r₀| ≤
      comparisonCost S D K g b n * δ := by
  rw [traceBand,freeRemainder,← add_assoc,sub_add_cancel,localBand,← sum_add_distrib]
  have h := abs_sum_le_sum_abs (fun j => A.localValue t ht q j n + A.extraValue t ht q j r₀ n)
    (middle A.h.n w b)
  refine h.trans (le_trans (sum_le_sum (fun j a =>
    A.combined_value t ht q j wide k₀ m s shared kp r₀ n δ d₀ (c j a))) ?_)
  rw [middle_sum A.length hu hw,comparisonCost,sum_mul]
  exact le_of_eq (sum_congr rfl fun j _ => congrArg (fun x => localCost S D K g x n * δ)
    (A.relative hu hw hg j))

#print axioms free_band
end Aligned
end YMCS.Torus.ParityClover.Grid
end
