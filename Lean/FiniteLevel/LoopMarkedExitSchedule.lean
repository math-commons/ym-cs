import LoopMarkedExitBridge
/-!
# Time windows with the same angular budget valid for every positive prefix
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
variable {ξ Z μ₁ H₁ r₀ t₀ : ℝ} {Y : Axis → Series Smoothing.Index}
    (ht : 0 < τ) (w₀ : WallDisk a Y) (z₁ : 0 ≤ Z)
    (space : StageRange l τ Z μ₁ a r₀ t₀) (x₀ : ξ ≤ 1/4)
    (h₁ : Offered l τ Z μ₁ H₁) {S : LadderScheme l τ k} {X : Companion}
    (f : X.ready S.setup.s₁ S.setup.s₂ S.setup.t a ξ r₀ t₀)
    (range : MarkedRange S X)


variable {B₀ H₂ β H₃ : ℝ}
    (room : Slot.Funds S.setup Z μ₁ H₂)
    (rt : rateOut S.setup.s₂ ≤ r₀)
    (env : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) B₀
      (Slot.budget S.setup H₁ H₂))


open Slot.PairSum

include ht in
theorem funded_scheme :
    ∃ Z H₂ L : ℝ, 0 ≤ Z ∧ 0 ≤ H₂ ∧
    ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ μ H₁ : ℝ, 0 < μ ∧ 0 ≤ H₁ ∧
    ∀ d : ℕ+, 2 ≤ d.val → ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/4 →
    ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
    ∀ k : ℤ, ∃ (S : LadderScheme l τ k) (X : Companion) (i₀ : ℕ), P₀ S.setup.s₂.r S.setup.t ∧
    Slot.Funds S.setup Z μ H₂ ∧
    Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) (Slot.Panel.tagCost d 4)
      (Slot.budget S.setup H₁ H₂) ∧
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H : ℝ, 0 < H ∧ ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ β : ℝ in atTop, 1 ≤ β ∧
      (∀ γ : ℝ, β ≤ γ → ∀ n : ℕ, i₀ ≤ n →
        Slot.PairSum.Range S.setup.s₂ S.setup.ε (Slot.budget S.setup H₁ H₂) γ
          (rateOut S.setup.s₂) d n) ∧
      ∀ n : ℕ, i₀ ≤ n → WindowHistory S X M ξ Z μ H₁ H₂ H β n d θ := by
  obtain ⟨a,Y,w,Z,L,z,all⟩ := guarded_scheme ht
  obtain ⟨H₂,L₂,h₂,buy⟩ := Slot.prepare_funds ht z
  refine ⟨Z,H₂,max L L₂,z,h₂,?_⟩
  intro l o high large
  obtain ⟨u,v⟩ := max_lt_iff.mp large
  obtain ⟨μ,r₀,t₀,st,sl⟩ := all l o high u
  obtain ⟨H₁,pH,links⟩ := st.rows
  obtain ⟨Q,near,got⟩ := buy l o high v μ r₀ st.positive st.room.positive
  refine ⟨μ,H₁,st.positive,pH,?_⟩
  intro d c₀ ξ pos small P₀ cap k
  let B₀ := Slot.Panel.tagCost d 4
  have count : 0 ≤ B₀ := by unfold B₀ Slot.Panel.tagCost; positivity
  obtain ⟨S,X,_,_,⟨ok,prep⟩,ready,res,_,range⟩ :=
    sl ξ pos _ (YMCS.Marked.XJ.Match.Compatible.NearZero.both cap near) (Slot.guardBudget l B₀ H₁ H₂)
      (fun _ _ => Slot.tolerance_pos _) k
  obtain ⟨room,c,r⟩ := got S.setup prep
  have en := Slot.funds_of_guard (p:=S.setup) res count (by omega) c
  obtain ⟨i₀,e⟩ := eventual_tests S.setup H₁ H₂ d (by omega) c₀
  obtain ⟨B,E⟩ := eventually_atTop.1 e
  refine ⟨S,X,i₀,ok,room,en,?_⟩
  intro P
  filter_upwards [shared_histories ht w z st small links ready range P] with j h M m b
  obtain ⟨H,ph,g⟩ := h M m b
  refine ⟨H,ph,?_⟩
  intro θ lo hi
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop B,g,
    late_cold M S.setup.s₂ S.setup.ε (Slot.budget S.setup H₁ H₂)
    (rateOut S.setup.s₂) d lo] with β tb be supply fr
  refine ⟨tb,fun γ hγ => E γ (be.trans hγ),?_⟩
  intro n hn
  have active := E β be n hn
  exact window_history d (by omega) active lo hi fr
    (multi_history ht st ready room r en active.2.1.live active.1 (supply n))

#print axioms funded_scheme
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection

