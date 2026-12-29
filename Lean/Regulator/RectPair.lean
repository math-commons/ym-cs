import RectLaunch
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


/-- Ordinary stopping histories or prefixes of longer histories are
both eligible. A common upper history is tested against each in turn. -/
def PressureWindow (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop) (σ T₀ : ℝ) :=
  ∀ T : ℝ, T₀ ≤ T → T ≤ exp (σ*T/2) ∧ ∀ F : ℝ, F ≤ exp (σ*T/2) →
    ∀ {M N : Shape}, Rect M N → SideFloor 1 T M →
    ∀ n x y, Observed p Q M F n x → Observed p Q N F n y →
      |x/count M - y/count N| ≤ 2*exp (-(σ*T))

theorem actual_window (hl : 16 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ) :
    ∃ σ T₀ : ℝ, 0 < σ ∧ 0 < T₀ ∧ PressureWindow p (p.dataAt γ D) σ T₀ := by
  obtain ⟨σ,j,h⟩ := uniform_track hl ht budget decayRate_pos (launch budget p.room.live)
    zero_lt_one
  obtain ⟨A,g⟩ := eventually_atTop.mp h
  exact ⟨σ,A,j,(g A le_rfl).1,fun T e => (g T e).2⟩

def Eligible (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (σ T₀ F : ℝ) (n : ℕ) (T x : ℝ) :=
  T₀ ≤ T ∧ F ≤ exp (σ*T/2) ∧
    ∃ M u, SideFloor 1 T M ∧ Observed p Q M F n u ∧ x = u/count M

theorem PressureWindow.meet (s : PressureWindow p Q σ T₀) (r : Along p Q) (f : p.B ≤ F)
    (u : Eligible p Q σ T₀ F n T₁ x) (v : Eligible p Q σ T₀ F n T₂ y) :
    x-2*exp (-(σ*T₁)) ≤ y+2*exp (-(σ*T₂)) := by
  obtain ⟨a,b,M,x,v₁,v₂,rfl⟩ := u
  obtain ⟨c,d,N,y,w₁,w₂,rfl⟩ := v
  obtain ⟨z,g⟩ := r.upper f n (Rect.common M N)
  have q : Observed p Q (Rect.common M N) F n (z n) := ⟨z,g.end_point,rfl⟩
  have l := (abs_le.mp ((s _ a).2 _ b (Rect.first M N) v₁ n _ _ v₂ q)).2
  have h := (abs_le.mp ((s _ c).2 _ d (Rect.second M N) w₁ n _ _ w₂ q)).1
  linarith only [l,h]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
