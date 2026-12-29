import LoopMarkedEquipped
/-!
# Keep the companion when imposing the terminal gauge section

This adapts inner_small in RadiusScheme. The terminal section radius can be
reduced without changing the marked rows or any of the transition witnesses.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial RegularCover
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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}


open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

theorem inner_fibers {X : Companion} {ξ r₀ t₀ : ℝ}
    (lift : X.ready p.s₁ p.s₂ p.t a ξ r₀ t₀) {P₀ : ℝ → ℝ → Prop} (ok : P₀ p.s₂.r p.t) {P : ℝ} {H₀ : ℕ}
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (gate : Gate p.t) (ready : WithFibers X p γ D P H₀) :
    ∃ (q : Setup l τ k) (m₀ : ℕ), Inner q m₀ ∧
      FoldBudget l k q.t q.c (rateOut q.s₂) γ D K μ ∧ Gate q.t ∧ P₀ q.s₂.r q.t ∧ X.ready q.s₁ q.s₂ q.t a ξ r₀ t₀ ∧
      WithFibers X q γ D P H₀ := by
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
  refine ⟨q,m,?_,budget,gate,ok,lift,?_⟩
  · intro M l₁ V a
    obtain ⟨g,d⟩ := w M l₁ V (fun x i j => (a x i j).trans (min_le_left _ _))
    obtain ⟨x,k,f⟩ := h d
    exact enter_iff.mpr ⟨g,x,by simpa using k,f.symm⟩
  intro n M β h
  obtain ⟨z,W,re,h₁,h₂,h₃,cube,stage,h₄,h₅,h₆⟩ := ready n M β h
  exact ⟨z,W,re,h₁,h₂,h₃,cube,stage,h₄,h₅,h₆.lower b⟩

def markedData (p : Setup l τ k) (γ D : ℝ) (X : Companion) (n : ℕ) (z : ℕ → Level) :=
  p.dataAt γ D n z ∧ X.atPrefix p.s₁ p.s₂ τ p.R p.K p.t n z

theorem WithFibers.along {X : Companion} {P : ℝ} {H₀ : ℕ}
    (f : WithFibers X p γ D P H₀) : Along p (markedData p γ D X) := by
  intro n M β high
  obtain ⟨z,W,re,m,e,c,_,_,run,b,h⟩ := f n M β high
  exact ⟨z,W,m,e,c,run.forget,⟨b,re⟩,h⟩

#print axioms inner_fibers
#print axioms WithFibers.along
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
