import LoopMarkedColdHistory
/-!
# Simultaneous tilted Wilson time windows at every depth in the fixed terminal regime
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
theorem window_scheme :
    ∃ Z H₂ L : ℝ, 0 ≤ Z ∧ 0 ≤ H₂ ∧
    ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ μ H₁ : ℝ, 0 < μ ∧ 0 ≤ H₁ ∧
    ∀ d : ℕ+, 2 ≤ d.val → ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/4 →
    ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
    ∀ k : ℤ, ∃ (S : LadderScheme l τ k) (X : Companion) (i₀ : ℕ), P₀ S.setup.s₂.r S.setup.t ∧
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H : ℝ, 0 < H ∧ ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, i₀ ≤ n →
      WindowHistory S X M ξ Z μ H₁ H₂ H β n d θ := by
  obtain ⟨Z,H₂,L,z,h₂,w⟩ := panel_scheme ht
  refine ⟨Z,H₂,L,z,h₂,?_⟩
  intro l o high large
  obtain ⟨μ,H₁,pm,ph,go⟩ := w l o high large
  refine ⟨μ,H₁,pm,ph,?_⟩
  intro d c ξ q small P₀ cap k
  obtain ⟨S,X,t,a⟩ := go (Slot.Panel.tagCost d 4)
    (by unfold Slot.Panel.tagCost; positivity) ξ q small P₀ cap k
  obtain ⟨i₀,p⟩ := eventual_tests S.setup H₁ H₂ d (by omega) c
  refine ⟨S,X,i₀,t,?_⟩
  intro P
  filter_upwards [a P] with j y M m b
  obtain ⟨H,g,v⟩ := y M m b
  refine ⟨H,g,?_⟩
  intro θ lo hi
  filter_upwards [p,v,late_cold M S.setup.s₂ S.setup.ε (Slot.budget S.setup H₁ H₂)
    (rateOut S.setup.s₂) d lo] with β u e fr n h
  exact window_history d (by omega) (u n h) lo hi fr (e n (u n h).2.1.live)

#print axioms window_scheme
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection

