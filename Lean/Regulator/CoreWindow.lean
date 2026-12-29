import RayCore
import CorePoint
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

theorem Charges.windows (c : Charges p γ D D' V d H₀) (hl : 2 ≤ l.val)
    (q : 0 < B) (w : count M < V*B^3) (f : Tendsto s L (𝓝 B)) :
    ∃ σ, ∀ᶠ j in atTop, ∀ᶠ i in L,
      ValidAt p γ D D' (H₀ (1/(2*B))) V d (1/(2*B)) σ (s i*l.val^j) ∧
        WindowSize (1/(2*B)) V (s i*l.val^j) (inputGrid l j M) := by
  obtain ⟨σ,_,r⟩ := c.2.2.2 (1/(2*B)) (by positivity)
  have lo : ∀ᶠ i in L, B/2 ≤ s i :=
    (f.eventually (lt_mem_nhds (half_lt_self q))).mono (fun i g => g.le)
  have x : FitsAt l B V 0 M := by simpa [FitsAt] using w
  have u : ∀ᶠ i in L, WindowSize (1/(2*B)) V (s i) M := by
    simpa only [roomAt,zoom,pow_zero,mul_one] using x.window f q
  refine ⟨σ,?_⟩
  filter_upwards [change_scale hl (half_pos q) lo r] with j g
  filter_upwards [g,u] with i y z
  exact ⟨y,input_window_at l j z⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
