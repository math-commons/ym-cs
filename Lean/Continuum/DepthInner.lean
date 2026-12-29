import MaskSetup
import DepthEquip

/-! Strengthening of MaskSetup from the YM3-CS checkout at 3e0e664.
The additional conclusions keep the witnesses for comparing depths. -/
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

/-- Choose a common terminal face cap inside the recorded chart,
without changing the restriction on any of the high variables. -/
theorem choose_trial_inner {P : ℝ} {H₀ : ℕ}
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (gate : Gate p.t) (ready : TrialEquipped p γ D P H₀) :
    ∃ (q : Setup l τ k) (m₀ : ℕ), Inner q m₀ ∧
      FoldBudget l k q.t q.c (rateOut q.s₂) γ D K μ ∧ Gate q.t ∧ TrialEquipped q γ D P H₀ := by
  obtain ⟨s,e,h⟩ := inscribe p.pos p.room.live
  obtain ⟨m,u,y,w⟩ := GaugeCover.input s e
  let r := min u p.r₀
  have f : 0 < r := lt_min y p.small
  have b : r ≤ p.r₀ := min_le_right _ _
  let q : Setup l τ k :=
    { p with
      r₀ := r
      small := f
      run := by
        intro n M β h
        obtain ⟨z,W,h₁,h₂,h₃,h₄,h₅⟩ := p.run n M β h
        exact ⟨z,W,h₁,h₂,h₃,h₄,h₅.lower b⟩ }
  refine ⟨q,m,?_,budget,gate,?_⟩
  · intro M l₁ V a
    obtain ⟨g,d⟩ := w M l₁ V (fun x i j => (a x i j).trans (min_le_left _ _))
    obtain ⟨x,k,f⟩ := h d
    exact enter_iff.mpr ⟨g,x,by simpa using k,f.symm⟩
  intro n M β h
  obtain ⟨z,W,h₁,h₂,h₃,cube,stage,h₄,h₅,h₆⟩ := ready n M β h
  exact ⟨z,W,h₁,h₂,h₃,cube,stage,h₄,h₅,h₆.lower b⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
