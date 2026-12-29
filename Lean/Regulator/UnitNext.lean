import UnitOrigin
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {t b c β ε δ : ℝ}
  {P : Field (fine l M) → ℝ} {E : Branch l M β τ P}
  {u : AngleSlot M → ℝ} {W₀ : Comparison.Window l M}
open YMCS.HighForm
variable {A : Field (fine l M) → ℝ} {B : Branch l M β τ A} {J : Laws (fine l M)}
variable {η γ cost : ℝ} {hs : 0 ≤ heat τ ε}
  {P' A' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'} {B' : Branch l N β τ A'}
  {W₁ : Comparison.Window l N} {J' : Laws (fine l N)}
  (a₀ : Rect M N)
  (one : LayerCut t c b ε δ η γ D B E J W₀ hs)
  (two : LayerCut t c b ε δ η γ D B' E' J' W₁ hs)
  (ht : 0 < τ) (pc : 0 < c) (cb : c < b)


def Plain (a : Rect M N) (t c cost : ℝ) (A : Field M → ℝ)
    (D : Field N → ℝ) (X : Laws M) (Y : Laws N) :=
  CoupledLaw a t c cost A D X Y ∧
  ∀ j, Track a t c (component X j) (component Y j) 1 cost

include ht pc cb one two in
theorem descend_plain {m : ℕ} {r : ℝ} (height : Tall m M)
    (he : 0 < ε) (hd : 0 < δ)
    (e₀ : 0 ≤ η) (g₀ : 0 < γ) (k₀ : 0 ≤ D)
    (fit : Fits l a₀ m η γ D (δ/ε) r cost)
    (old : Plain (a₀.finer l) t c cost A A' J J') :
    Plain a₀ t c (Forest.count N*exp (-r)) B.output B'.output (J.out W₀.cut hs) (J'.out W₁.cut hs) := by
  refine ⟨descend a₀ one two ht pc cb height he hd e₀ g₀ k₀ fit old.1,?_⟩
  intro j
  have dr := next_germ a₀ two old.1.periodic
  obtain ⟨dc,c₀,_⟩ := next_copy a₀ one two ht old.1.copy old.1.periodic
  exact push_forward a₀ one.localAt two.localAt one.window two.window pc c₀ dc dr
    one.read two.read two.price (fun _ => old.1.turns _) height he hd hs e₀ g₀ k₀ fit j (old.2 j)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
