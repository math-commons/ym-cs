import CoreChoice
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

lemma ReadAt.inside {J : Laws M} (w : ReadAt p γ D M F n J)
    {U : Field M} (r : Forest.flat p.r₀ U)
    {g : Frames M} {z : AngleSlot M → ℝ} (e : expPoint p.t z = rotate g U) :
    reducedAt p J U = J.a (expPoint p.t z) / J.a 1 := by
  obtain ⟨_,path⟩ := w
  rw [reducedAt,Set.indicator_of_mem (show U ∈ Laws.flatSet M p.r₀ from r),
    e,path.laws.1.a.inv g U]

lemma in_chart {U : Field M} (r : Reenters p.t p.c U) :
    ∃ z : AngleSlot M → ℝ, ‖z‖ ≤ p.c ∧ ∃ g : Frames M,
      expPoint p.t z = rotate g U := by
  obtain ⟨g,z,t,e⟩ := enter_iff.mp r
  exact ⟨z,by simpa using t,g,e⟩

lemma reduced_integrable (p : Setup l τ k) (J : Laws M) :
    Integrable (reducedAt p J) (prior M) :=
  (J.ia.div_const _).indicator (Laws.visible _ _)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
