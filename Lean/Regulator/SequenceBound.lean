import CoreLimits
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

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

open ShortTrace (Settles Below adjusted traceAt normalized)
variable {H₀ : ℝ → ℝ} {v r : ℕ}

theorem Charges.bounded (c : Charges p γ D D' V d H₀) (hl : 2 ≤ l.val)
    (q : 0 < B) (f : Tendsto s L (𝓝 B)) (g : Tendsto depth L atTop)
    (x : FitsAt l B V h M) :
    ∀ᶠ j in atTop, ∃ R : ℝ, ∀ᶠ i in L, ‖fixedAt p γ D D' (H₀ (roomAt l B h)) d M
      (zoom l s h) (left depth h) j i‖ ≤ R := by
  have u : Tendsto (zoom l s h) L (𝓝 (B*l.val^h)) := f.mul_const _
  obtain ⟨σ,r⟩ := c.windows hl (by positivity : 0 < B*l.val^h) x u
  filter_upwards [r] with j w
  have a : Admits p γ D D' (H₀ (roomAt l B h)) V d (roomAt l B h) σ
      (inputGrid l j M) (zoom l (zoom l s h) j) (left (left depth h) j) L := by
    filter_upwards [w,(left_grows (left_grows g h) j).eventually
      (eventually_gt_atTop 0)] with i y v
    exact ⟨y.1,y.2,v⟩
  exact a.bounded (u.mul_const _)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
