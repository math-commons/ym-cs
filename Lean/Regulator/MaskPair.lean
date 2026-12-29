import MaskStop
import MaskDecay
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

theorem assemble (q : 0 < B) (u : Tendsto s L (𝓝 B))
    (z : Tendsto depth L atTop) (v : 0 < d) (w : 0 < σ)
    (lo : ∀ᶠ i in L, b ≤ s i) (along : Along p (p.dataAt γ D))
    (valid : ∀ᶠ i in L, ValidAt p γ D D' A V d a σ (s i*l.val^h))
    (x : ∀ᶠ i in L, WindowSize a V (s i) M) (y : ∀ᶠ i in L, WindowSize a V (s i) N)
    (target : ∃ e, Tendsto (fixedAt p γ D D' A d M s depth h) L (𝓝 e))
    (ref : ∃ e, Tendsto (fixedAt p γ D D' A d N s depth h) L (𝓝 e)) :
    Nonempty (Torus.Pressure.Pair L (fullAt l k M s depth) (fullAt l k N s depth)
      (fun _ => count M / count N) (stepError l M b d σ h)) := by
  have t := lo.mono (fun _ f => (step_error l M v w f h).1)
  obtain ⟨X,X₀⟩ := target
  obtain ⟨Y,Y₀⟩ := ref
  obtain ⟨W,W₀⟩ := restore_fixed q u valid x t depth
  obtain ⟨U,U₀⟩ := restore_fixed q u valid y t depth
  refine ⟨⟨⟨_,_,X,1,W,zero_lt_one,X₀,W₀⟩,⟨_,_,Y,1,U,zero_lt_one,Y₀,U₀⟩,?_⟩⟩
  filter_upwards [valid,x,y,lo,z.eventually (eventually_ge_atTop h)] with i g e f j r
  have a₀ := (g.pair_price along (input_window_at l h e) (input_window_at l h f)
    (depth i-h)).trans (step_error l M v w j h).2
  rw [same_ratio,raw_start M l k _ r,raw_start N l k _ r] at a₀
  exact a₀

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
