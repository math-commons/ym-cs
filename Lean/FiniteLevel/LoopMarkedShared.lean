import LoopMarkedReference
/-!
# Real Wilson choices and signed normalization on the fixed-terminal regime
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

include ht in
theorem shared_selection :
    ∃ Z L : ℝ, 0 ≤ Z ∧
    ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ μ H₁ : ℝ, 0 < μ ∧ 0 ≤ H₁ ∧
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/4 → ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
    ∀ k : ℤ, ∃ (S : LadderScheme l τ k) (X : Companion), P₀ S.setup.s₂.r S.setup.t ∧
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, SharedHistory S X M ξ Z μ H₁ H β n := by
  obtain ⟨a,Y,w,Z,L,z,all⟩ := marked_scheme ht
  refine ⟨Z,L,z,?_⟩
  intro l o high large
  obtain ⟨μ,r₀,t₀,range,schemes⟩ := all l o high large
  obtain ⟨H₁,pH,links⟩ := range.rows
  refine ⟨μ,H₁,range.positive,pH,?_⟩
  intro ξ pos small P₀ cap k
  obtain ⟨S,X,_,_,ok,u,_,v⟩ := schemes ξ pos P₀ cap k
  exact ⟨S,X,ok,shared_histories ht w z range small links u v⟩

#print axioms shared_selection
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
