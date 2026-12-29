import CoreMajor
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

theorem Admits.limit [L.NeBot] [L.IsCountablyGenerated]
    (ad : Admits p γ D D' A V d a σ M s depth L)
    (f : Tendsto s L (𝓝 B)) (t : CoreTest (coreRow p γ D D' A d M s depth) L) :
    ∃ y, Tendsto (fun i => capZ p γ D D' A d (s i) M (depth i)) L (𝓝 y) := by
  obtain ⟨R,v⟩ := ad.uniform f
  choose y u using ad.pointwise f t
  refine ⟨∫ U, y U ∂prior M,?_⟩
  exact tendsto_integral_filter_of_dominated_convergence
    (F := coreAt p γ D D' A d M s depth) (fun _ => R)
    (Eventually.of_forall fun i => (reduced_integrable p _).aestronglyMeasurable)
    (v.mono fun i e => ae_of_all _ e) (integrable_const _) (ae_of_all _ u)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
