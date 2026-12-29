import RectUniform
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


/-- Combine the unbounded-volume mass estimate with actual signed
return on small physical boxes. The same price is used in both. -/
def PhysicalResult (p : Setup l τ k) (γ D : ℝ) :=
  let Q := p.dataAt γ D
  ∃ σ T R V d : ℝ, 0 < σ ∧ 0 < T ∧ 0 < V ∧ 0 < d ∧
    Along p Q ∧ PressureWindow p Q σ T ∧
    (∀ F, p.B ≤ F → BulkLimit p Q F (bulkLoss p Q σ T F)) ∧
    Extensive p Q R ∧ UniformReturn p Q R V d

lemma PhysicalResult.scalar (x : PhysicalResult p γ D) : SignedComparison p γ D := by
  obtain ⟨σ,T,R,_,_,q,u,_,_,a,b,c,e,_⟩ := x
  exact ⟨σ,T,R,q,u,a,b,c,e⟩

theorem physical (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {D' K' : ℝ} (q : ReadyAlong p (p.dataAt γ D) m D' C E K') :
    PhysicalResult p γ D := by
  have ready : Equipped p γ D := q.2.1
  let m₀ : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨r,g,rg,_⟩ := ready.calibrate (m := m₀) hl ht budget
    (by unfold m₀; simp) (by unfold m₀; simp)
  obtain ⟨σ,T,h,j,s⟩ := actual_window (by omega) ht budget
  obtain ⟨V,v,u⟩ := s.return_range h q (by omega) ht g rg
  refine ⟨σ,T,p.rate D',V,Forest.rejectionRate l r,h,j,v,?_,q.2.1,s,
    fun _ f => s.limit h q.2.1 f,s.extensive h q (by omega),u⟩
  unfold Forest.rejectionRate
  positivity

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
