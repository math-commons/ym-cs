import RectExtensive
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

theorem Extensive.bounded {R : ℝ} (s : Extensive p Q R) : UniformMass p := by
  refine ⟨R,?_⟩
  intro a V ha _
  obtain ⟨A,c,h⟩ := s a ha
  refine ⟨A*V,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with F t y M b n
  obtain ⟨x,z,e,_,w⟩ := t _ b.1 n
  refine ⟨x,z,e,w.trans (exp_le_exp.mpr ?_)⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity : 0 < F^3)).mpr b.2) c) _

/-- The window, intensive counterterm and mass estimate are obtained
with one setup and the same test on recorded histories. -/
def SignedComparison (p : Setup l τ k) (γ D : ℝ) :=
  let Q := p.dataAt γ D
  ∃ σ T₀ R : ℝ, 0 < σ ∧ 0 < T₀ ∧ Along p Q ∧ PressureWindow p Q σ T₀ ∧
    (∀ F, p.B ≤ F → BulkLimit p Q F (bulkLoss p Q σ T₀ F)) ∧ Extensive p Q R

theorem signed (hl : 16 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {D' C E K' : ℝ} (q : ReadyAlong p (p.dataAt γ D) m D' C E K') :
    SignedComparison p γ D := by
  obtain ⟨σ,T₀,h,j,s⟩ := actual_window hl ht budget
  exact ⟨σ,T₀,p.rate D',h,j,q.2.1,s,fun _ f => s.limit h q.2.1 f,
    s.extensive h q (by omega)⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
