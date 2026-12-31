import ParityMixedHistory
import ParityRootSplit
/-!
# Exact finite sum inside the mixed response integral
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
open YMCS.Curvature.Jet.Response

def contribution (Y : t.High j) (x : t.LiftedFields) (i : Fin (A.h.n+1)) :=
  let u := t.signed q j
  let μ := t.standard j
  let f := fun k => A.mixedTerm t ht q i k (t.exitAt i x)
  Integrates.centered μ u.X Y * f (some 1) +
    Integrates.centered μ u.Y Y * f (some 0) + f none

theorem mixed_contributions (Y : t.High j) (x : t.LiftedFields) (e : A.testsPair t q j Y x) :
    A.mixedTerms t ht q j Y = ∑ i ∈ Finset.Iio j, A.contribution t ht q j Y x i := by
  simp only [contribution,Finset.sum_add_distrib,← Finset.mul_sum,
    ← A.mixed_sum t ht q j (some 1) Y x e,← A.mixed_sum t ht q j (some 0) Y x e,
    ← A.mixed_sum t ht q j none Y x e]
  rfl

#print axioms mixed_contributions
end Aligned
end YMCS.Torus.ParityClover.Grid
end
