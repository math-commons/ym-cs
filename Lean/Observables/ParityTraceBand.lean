import ParityTraceValue
/-!
# Separating the recent connected comparison from the Gaussian remainder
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

variable (n : ℕ) (lag : j.val ≤ i.val+n)
open Integrates
variable {p : ℕ} (kp : 2 * K^2 ≤ (2:ℝ)^p)


def localBand (b n : ℕ) :=
  ∑ j ∈ middle A.h.n w b, A.localValue t ht q j n

def gaussianRemainder (b n : ℕ) :=
  (∑ j ∈ middle A.h.n w b, A.memoryValue t ht q j n) + A.complement t ht q b

def traceBand (b n : ℕ) := A.localBand t ht q b n - A.gaussianRemainder t ht q b n

def traceBandPrice (r : Rule S.setup) (D g : ℝ) (b : ℕ) :=
  ∑ j : Fin (2*b), 6 * Passage.oldPrice r D (position l j) * (g/4)

include wide k₀ m s shared kp in
theorem trace_band (hg : 0 < g) (hu : b ≤ u) (hw : b+n ≤ w) :
    |A.residualBand t ht q b n - A.traceBand t ht q b n| ≤
      traceBandPrice r D g b / (l.val:ℝ)^n := by
  have e : b ≤ w := by omega
  rw [residualBand,traceBand,localBand,gaussianRemainder,← sub_sub,← sum_sub_distrib,
    sub_sub_sub_cancel_right,← sum_sub_distrib,middle_sum A.length hu e,
    traceBandPrice,Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have j₀ : n ≤ (A.index hu e j).val := by
    change n ≤ w-b+j.val
    omega
  have h := A.trace_scaled t ht q (A.index hu e j) wide k₀ m s shared n kp j₀
  rw [A.relative hu e hg] at h
  exact h

#print axioms trace_band
end Aligned
end YMCS.Torus.ParityClover.Grid
end
