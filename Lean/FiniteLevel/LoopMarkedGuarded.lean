import LoopMarkedChosenGuard
/-!
# Simultaneous high scale guard and common ladder selection

This version of marked_scheme reserves a bound chosen after the angular data.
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
open Stable
open Forest.Fold (roomier)

lemma ready_guard {X : Companion} {η ξ r₀ t₀ : ℝ} {p : Setup l τ k}
    (a₀ : 0 < a) (pe : 0 < η) (e : η ≤ ξ)
    (r : X.ready p.s₁ p.s₂ p.t a η r₀ t₀) :
    X.ready p.s₁ p.s₂ p.t a ξ r₀ t₀ ∧ scaleHigh p.s₂ ≤ a*η/4*p.t := by
  have h := (uniform_ok l X.rate X.elliptic X.pointRate).1
  have g : uniformRadius l X.rate X.elliptic X.pointRate ≤ 1 :=
    inv_le_one_of_one_le₀ (le_max_left _ _)
  have j := p.pos
  refine ⟨⟨r.1,r.2.1,r.2.2.1,r.2.2.2.trans ?_⟩,r.2.2.2.trans ?_⟩
  · gcongr
  gcongr
  exact mul_le_of_le_one_right a₀.le g

theorem guarded_scheme (ht : 0 < τ) :
    ∃ a : ℝ, ∃ Y, WallDisk a Y ∧
    ∃ Z L : ℝ, 0 ≤ Z ∧
    ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ μ₁ r₀ t₀, StageRange l τ Z μ₁ a r₀ t₀ ∧
    ∀ (ξ : ℝ), 0 < ξ → ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
    ∀ guard : ℝ → ℝ → ℝ, (∀ r t, 0 < guard r t) →
      ∀ k : ℤ, ∃ (S : LadderScheme l τ k) (X : Companion) (P : ℝ) (H₀ : ℕ),
        P₀ S.setup.s₂.r S.setup.t ∧ X.ready S.setup.s₁ S.setup.s₂ S.setup.t a ξ r₀ t₀ ∧
        scaleHigh S.setup.s₂ ≤ guard S.setup.s₂.r S.setup.t ∧
        WithFibers X S.setup S.rate S.bound P H₀ ∧ MarkedRange S X := by
  obtain ⟨a,Y,w,Z,L,z₀,range⟩ := stage_range ht
  obtain ⟨L₁,h⟩ := open_disks ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  refine ⟨a,Y,w,Z,max L (max L₁ L₂),z₀,?_⟩
  intro l o hl large
  obtain ⟨u,e⟩ := max_lt_iff.mp large
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨μ₁,r₀,t₀,st⟩ := range l o hl u
  refine ⟨μ₁,r₀,t₀,st,?_⟩
  intro ξ hξ P₀ cap guard pos k
  obtain ⟨⟨_,room,x⟩,sm⟩ := h l o hl i
  have jets := (g l o (by omega) j).2
  obtain ⟨η,pe,e,chosen⟩ :=
    choose_guard (by omega) ht room x w.pos hξ st.room.positive st.room.size P₀ cap guard pos
  have trial := iteration_fibers chosen (by omega) ht sm (fun n => (jets n).1) k
  obtain ⟨X,q,γ,A,C,μ,E,H₀,gate,ok,pay,lib,ready⟩ := setup_fibers trial
  obtain ⟨p,m,f,b,_,bound₀,lift,goods⟩ := inner_fibers (P₀:=fun r t => P₀ r t ∧ a*η/4*t ≤ guard r t) lib ok pay gate ready
  obtain ⟨fit,fine⟩ := ready_guard (p:=p) w.pos pe e lift
  have r := trial_equips goods.plain
  obtain ⟨_,D,_,_,_,s⟩ := r.ready_along hl ht b
  let m₀ : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨ρ,y,t,_⟩ := r.calibrate (m:=m₀) hl ht b (by unfold m₀; simp) (by unfold m₀; simp)
  obtain ⟨_,_,h,_,win⟩ := actual_window (by omega) ht b
  obtain ⟨V,v,u⟩ := select_ladders win h s hl ht y t
  have z := u.returns y
  have pos := reduced_pos l y
  rw [show reduced l ρ = 64*(reduced l ρ/64) by ring] at z
  let base : CapScheme l τ k :=
    ⟨p,γ,A,reduced l ρ/64,by positivity,⟨C,μ,b⟩,⟨m,f⟩,YMCS.Marked.XJ.Match.Compatible.return_words z (by positivity) v⟩
  exact ⟨⟨base,p.rate D,V,ρ,v,y,rfl,u⟩,X,E,H₀,bound₀.1,fit,fine.trans bound₀.2,goods,
    t.mass_along (by omega) ht y (by simp [m₀,base]) goods.along⟩

#print axioms ready_guard
#print axioms guarded_scheme
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
