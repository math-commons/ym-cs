import ProfileSum
import CostVariation
/-! Uniform counting for the actual joint coordinates. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {I J : Type} (l : ℕ+) (m : I → Shape)

def siteOf (l : ℕ+) (M : Shape) (e : AngleSlot (fine l M)) :=
  scaledSite (M := M) l e.1.1

theorem pack_fine : Packed (fun i => siteOf l (m i)) := by
  intro s hs
  have d : 0 < s * (1/l.val) := by positivity
  refine ⟨volume _,volume_nonneg d,fun i x => le_trans ?_ (single d x.get)⟩
  apply sum_le_sum
  intro y _
  change exp (-s * dist (rescale l (m i) (locate x.get))
    (rescale l (m i) (fineMark (fine l (m i)) y))) ≤ _
  rw [rescale,rescale,YMCS.Ward.Path.scaled (by positivity),point,← mul_assoc,neg_mul]

theorem pack_coarse : Packed (fun i => rawMark l (m i)) := by
  let w (i : I) : AngleSlot (m i) → AngleSlot (fine l (m i)) :=
    fun y => ((start l y.1.1,y.1.2),y.2)
  exact (pack_fine l m).via w fun i a b h =>
    Prod.ext (Prod.ext (Schur.Estimate.source_inj l (m i) (Prod.mk.inj (Prod.mk.inj h).1).1)
      (Prod.mk.inj (Prod.mk.inj h).1).2) (Prod.mk.inj h).2

theorem pack_high : Packed (fun i (x : Slot l (m i)) => loc x) :=
  (pack_fine l m).via (fun i (x : Slot l (m i)) => (x.1.val,x.2)) fun _ _ _ h =>
    Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem pack_joint : Packed (fun i => marks l (m i)) :=
  (pack_high l m).both (pack_coarse l m)

theorem pack_links : Packed (fun i (e : Site (m i) × Axis) => Slice.corner l (m i) e.1) :=
  (pack_coarse l m).via (fun i (x : Site (m i) × Axis) => (x,0)) fun _ _ _ h =>
    (Prod.mk.inj h).1

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
