import CoreWindow
import CoreDominated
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

def CoefficientLimits (p : Setup l τ k) (γ D D' V d : ℝ) (H₀ : ℝ → ℝ) :=
  ∀ B : ℝ, 0 < B → ∀ M, Forest.count M < V*B^3 →
    ∀ᶠ j in atTop, CoreTest
      (coreRow p γ D D' (H₀ (1/(2*B))) d (inputGrid l j M)
        (fun t : ℝ × ℕ => t.1*l.val^j) Prod.snd)
      ((𝓝 B) ×ˢ (atTop : Filter ℕ))

theorem Charges.coefficients (c : Charges p γ D D' V d H₀) (hl : 2 ≤ l.val)
    (w : CoefficientLimits p γ D D' V d H₀) :
    CapLimits p γ D D' V d H₀ := by
  intro B q M x
  have f : Tendsto (fun t : ℝ × ℕ => t.1) ((𝓝 B) ×ˢ (atTop : Filter ℕ)) (𝓝 B) :=
    tendsto_fst
  obtain ⟨σ,r⟩ := c.windows hl q x f
  filter_upwards [r,w B q M x] with j h t
  apply Admits.limit (a := 1/(2*B)) (σ := σ) (V := V) _ (f.mul_const _) t
  have g : Tendsto (fun t : ℝ × ℕ => t.2) ((𝓝 B) ×ˢ (atTop : Filter ℕ)) atTop :=
    tendsto_snd
  filter_upwards [h,g.eventually (eventually_gt_atTop 0)] with i v z
  exact ⟨v.1,v.2,z⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
