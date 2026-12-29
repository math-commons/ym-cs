import RadiusDeck

/-!
# Choose actual ladders after imposing joint radius constraints
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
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

theorem inner_small {P₀ : ℝ → ℝ → Prop} (ok : P₀ p.s₂.r p.t) {P : ℝ} {H₀ : ℕ}
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (gate : Gate p.t) (ready : TrialEquipped p γ D P H₀) :
    ∃ (q : Setup l τ k) (m₀ : ℕ), Inner q m₀ ∧
      FoldBudget l k q.t q.c (rateOut q.s₂) γ D K μ ∧ Gate q.t ∧ P₀ q.s₂.r q.t ∧ TrialEquipped q γ D P H₀ := by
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
  refine ⟨q,m,?_,budget,gate,ok,?_⟩
  · intro M l₁ V a
    obtain ⟨g,d⟩ := w M l₁ V (fun x i j => (a x i j).trans (min_le_left _ _))
    obtain ⟨x,k,f⟩ := h d
    exact enter_iff.mpr ⟨g,x,by simpa using k,f.symm⟩
  intro n M β h
  obtain ⟨z,W,h₁,h₂,h₃,cube,stage,h₄,h₅,h₆⟩ := ready n M β h
  exact ⟨z,W,h₁,h₂,h₃,cube,stage,h₄,h₅,h₆.lower b⟩


open YMCS.Descent in
theorem small_ladders (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
        ∃ S : LadderScheme l τ k, P₀ S.setup.s₂.r S.setup.t := by
  obtain ⟨L₁,h⟩ := uniform_trial_input ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e k P₀ c₀
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl i
  have a := (g l o (by omega) j).2
  have trial := iteration_small P₀ c₀ (by omega) ht x sm (fun n => (a n).1) k
  obtain ⟨q,γ,A,C,μ,E,H₀,gate,ok,w,ready⟩ := setup_small trial
  obtain ⟨p,m,f,b,u,bound₀,r₀⟩ := inner_small ok w gate ready
  have r := trial_equips r₀
  obtain ⟨_,D,_,_,_,s⟩ := r.ready_along hl ht b
  let m₀ : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨ρ,y,t,_⟩ := r.calibrate (m:=m₀) hl ht b (by unfold m₀; simp) (by unfold m₀; simp)
  obtain ⟨_,_,h,_,win⟩ := actual_window (by omega) ht b
  obtain ⟨V,v,a⟩ := select_ladders win h s hl ht y t
  have z := a.returns y
  have pos := reduced_pos l y
  rw [show reduced l ρ = 64*(reduced l ρ/64) by ring] at z
  let cap : CapScheme l τ k :=
    ⟨p,γ,A,reduced l ρ/64,by positivity,⟨C,μ,b⟩,⟨m,f⟩,YMCS.Marked.XJ.Match.Compatible.return_words z (by positivity) v⟩
  exact ⟨⟨cap,p.rate D,V,ρ,v,y,rfl,a⟩,bound₀⟩

#print axioms inner_small
#print axioms small_ladders

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
