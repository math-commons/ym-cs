import LoopStepNarrowTrial
/-!
# Actual unmarked depth convergence with arbitrary auxiliary radii
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving


open YMCS.Torus.ObservationGrid YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

open ScoreRows.Propagation.Assembly.Moving.Sequence
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.ClassicalTail
open YMCS.Ward YMCS.Vertices
open Retained
open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {l : ℕ+} {τ L₀ d₁ d₂ : ℝ} {k : ℤ}



/-- The fixed-level setup of DepthEquip with the chosen bounds retained. -/
theorem chosen (dsk : Narrow d₁ d₂ l τ k) :
    ∃ (p : Axial.Setup l τ k) (γ D cost μ P : ℝ) (H₀ : ℕ), p.ε ≤ d₁ ∧ p.c*p.t ≤ d₂ ∧ Gate p.t ∧
      FoldBudget l k p.t p.c (rateOut p.s₂) γ D cost μ ∧ TrialEquipped p γ D P H₀ := by
  obtain ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,γ,D',cost,μ,m,x,C,u,v,B,P,H₀,
    p₂,p₃,h,ad,hd,w,i,e,p,j,u₀,g,cap,low,res,budget,all⟩ := dsk
  obtain ⟨D,_,y⟩ := Forest.WilsonBall.initial_ball k
  obtain ⟨B₀,v₀⟩ := eventually_atTop.1 y
  let p₀ : Axial.Setup l τ k := {
    s₁ := s₁, s₂ := s₂, R := R, K := K, t := t, a := a, b := b, c := c, r := r, d := d
    ε := ε, L := L, T := T, C₂ := C₂, C₃ := C₃, m := m, r₀ := x, C := max C D
    c₀ := u, t₀ := v, B := max B B₀, p₂ := p₂, p₃ := p₃, pos := h.pos, ad := ad, hd := hd
    wide := w, small := i, cost := e.trans (le_max_left _ _), low := p, power := j
    large := g.trans (le_max_left _ _), room := res
    root := fun {_} hw {_} width =>
      v₀ _ ((le_max_right _ _).trans hw) width (le_max_right _ _) u₀
    run := by
      intro n M β b₁
      obtain ⟨z,W,t₁,t₂,prices,_,_,run,_,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
      refine ⟨z,W,t₁,t₂,prices,run.forget,?_⟩
      intro tall book I J T plan pay loc
      obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
      exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩
  }
  refine ⟨p₀,γ,D',cost,μ,P,H₀,cap,low,h,budget,?_⟩
  intro n M β b₁
  obtain ⟨z,W,t₁,t₂,prices,st,cube,run,data,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
  refine ⟨z,W,t₁,t₂,prices,st,cube,run,data,?_⟩
  intro tall book I J T plan pay loc
  obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
  exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩


open YMCS.Descent in
theorem auxiliary (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∀ d₁ d₂ : ℝ, 0 < d₁ → 0 < d₂ →
        ∃ (p : Axial.Setup l τ k) (γ D P : ℝ) (H₀ : ℕ),
          p.ε ≤ d₁ ∧ p.c*p.t ≤ d₂ ∧ Tracing p γ D P H₀ := by
  obtain ⟨L₁,h⟩ := uniform_trial_input ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e k d₁ d₂ e₁ e₂
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl i
  have a := (g l o (by omega) j).2
  have trial := narrow e₁ e₂ (by omega) ht x sm (fun n => (a n).1) k
  obtain ⟨p,γ,A,C,μ,E,H₀,y,z,gate,w,ready⟩ := chosen trial
  exact ⟨p,γ,A,E,H₀,y,z,gate,⟨C,μ,w⟩,ready,a⟩

end Canonical

end Step

#print axioms Step.Canonical.chosen
#print axioms Step.Canonical.auxiliary

end YMCS.Torus.WilsonLoop.Time
