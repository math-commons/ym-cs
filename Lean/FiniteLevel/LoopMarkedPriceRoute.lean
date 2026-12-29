import LoopMarkedBondRows
/-!
# From the composed spectral rows to the matrix price at every parent
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

open YMCS.Ward.Curvature
open ScoreRows.Propagation
variable {p : Setup l τ k} {q H : ℝ} {P : Shape} {d : ℕ}
    {T : Field M → Field N} {a : Site N → Site M}
    {F : Field P → Field M} {u : Site M → Site P}

open ScoreRows.Propagation.Assembly Conversion
variable {G σ : ℝ} (hσ : 0 ≤ σ)

lemma rate_cost (r : 2*σ*(1/(l.val:ℝ)) = p.s₂.r) (x : Site M) (F : Series (AngleSlot M)) :
    cost (w (locate ∘ AnalyticHistory.tail) (angleRate l hσ) {locate x}) F =
    cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) F := by
  unfold siteCost cost
  apply tsum_congr
  intro m
  simp only [w,r]

include hσ in
theorem Route.priced (r : Route p q H T a d)
    (z : SingleChart p.t) (n : Narrow l p.t) (g : Continuation.Gate p.t)
    (e : Allow p q H G) (slow : p.s₂.r ≤ 1) (same : 2*σ*(1/(l.val:ℝ)) = p.s₂.r)
    (C : Contour N) (V : Boxes C M p.t p.c)
    (h : ∀ i, (V i).value = (ColourPath.cells p.t p.c C i).value ∘ T) :
    MatrixPrice l hσ (a ∘ ColourPath.bases C) V (reduced l (stationaryFee p H) d) := by
  have shape := r.sizes
  subst N
  obtain ⟨X,U,f⟩ := r.atlas z n g e
  intro i a₀ c₀
  rw [rate_cost hσ same,r.parent]
  exact f.price (ColourPath.startSite C i) (ColourPath.direction C i)
    (h i) slow a₀ c₀

#print axioms rate_cost
#print axioms Route.priced
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
