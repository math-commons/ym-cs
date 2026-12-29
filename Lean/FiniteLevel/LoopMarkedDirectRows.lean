import LoopMarkedDirectMore
/-!
# An angular bound for the exact composed field at the terminal chart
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

variable {Y : Field M → Field (subGrid l M d)}
    {W : Field (subGrid l M d) → Field (subGrid l M (d+1))}

lemma Route.realise (r : Route p q H T a d) (z : SingleChart p.t)
    (c : 0 ≤ q) (f : LocalLift.fee p q < 1) {Y : Field M → Field (subGrid l M d)}
    (y : HEq T Y) : Direct p q H d Y := by
  induction r with
  | stop => exact direct_zero z c f y
  | @grow M N P d T F u step tail ih =>
    have e := tail.sizes
    subst M
    have e : N = subGrid l P (d+1) := (Route.grow step tail).sizes
    subst N
    have v := eq_of_heq y
    subst Y
    exact (ih (HEq.refl F)).more step

variable {G : ℝ}

structure ExactAtlas (p : Setup l τ k) (d : ℕ) (H : ℝ)
    (Y : Field M → Field (subGrid l M d)) (X : Atlas l M) (V : Views l M) : Prop where
  reads : StageRead p (atlasStage l M X d) (V d)
  fits : ∀ U, InPatch p U → LocalLift.view p (V d) U = Y U
  bill : ∀ a x j, cost (rowCost p d M x) (X d a x j) ≤
    min 1 (intervalBound p H/(l.val:ℝ)^d)

theorem Route.atlas {u : Site (subGrid l M d) → Site M} (r : Route p q H Y u d)
    (z : SingleChart p.t) (n : Narrow l p.t) (g : Continuation.Gate p.t)
    (e : Allow p q H G) :
    ∃ X V, ExactAtlas p d H Y X V := by
  obtain ⟨B,V,f,h,k⟩ := r.realise z e.qpos e.strict (HEq.refl Y)
  obtain ⟨X,a⟩ := f.read
  have b := h.interval z n g e f a le_rfl
  refine ⟨X,V,a d le_rfl,k,?_⟩
  intro c x j
  rw [div_eq_mul_inv,← atlas_scale l M X d]
  exact b.link z (a _ le_rfl) c x j

#print axioms Route.realise
#print axioms Route.atlas
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
