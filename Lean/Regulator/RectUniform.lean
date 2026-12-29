import RectRecovery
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


theorem PressureWindow.return_range (s : PressureWindow p Q σ T₀) (j₀ : 0 < σ)
    {K₀ : ℝ} {m₀ : ℕ+} (ready : ReadyAlong p Q m D C E K₀)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (g : 0 < ρ) (rg : RateRange p m₀ ρ) :
    ∃ V : ℝ, 0 < V ∧ UniformReturn p Q (p.rate D) V (Forest.rejectionRate l ρ) := by
  have j : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  obtain ⟨V,v,h⟩ := saving hl p ready.1 j
  obtain ⟨B,r⟩ := eventually_atTop.mp (rg.2 _ v)
  refine ⟨V,v,?_⟩
  intro a ha
  obtain ⟨A,b,t⟩ := s.quote j₀ ready hl ha
  refine ⟨A,b,?_⟩
  filter_upwards [window_room p ha v,h _ b,t,eventually_ge_atTop p.B,
    eventually_ge_atTop B,higher m₀.val ha] with F w y q f e tall M size n
  have a₁ := w M size
  have a₂ := zero_lt_one.trans_le (p.large.trans f)
  have v₁ := (div_le_iff₀ (by positivity : 0 < F^3)).mpr size.2
  obtain ⟨u,r₀⟩ := y _ (div_pos (Forest.count_pos M) (pow_pos a₂ 3)).le v₁
  refine restore_at ready.2.1 ready.1 hl ht f a₁.1 a₁.2 r₀ ?_ v₁
    (fun _ z => r _ (e.trans z)) (fun o => q size.1 o)
  intro i
  exact_mod_cast tall.trans (size.1 i)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
