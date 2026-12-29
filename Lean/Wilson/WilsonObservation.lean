import WilsonKeep
/-!
# Exact observed plan carrying every temporal and spatial test and the clipped failure bound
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



variable {h : ℕ} {r η H₄ d₀ S₀ d₁ F₀ : ℝ} {bgt : Comparison.Budget}


open Slot.PairSum

structure CommonHistory (S : LadderScheme l τ k) (X : Companion) (M : Shape)
    (ξ Z μ₁ H₁ H D β η : ℝ) (n : ℕ) where
  record : LedgerAt S X M ξ Z μ₁ H₁ H D β η n
  path : Slot.Plan S.setup.s₁ S.setup.s₂ S.setup.R S.setup.K S.setup.t S.setup.c τ
    S.setup.ε ξ Z μ₁ H₁ (Slice.rate_pos S.setup.s₂).le (record.z 0).grid
    (record.z 0).coupling k n (record.z n).grid (record.z n).coupling record.J.a
    (Slot.flow record.plan)
  fails : FailsAt (unitPrice S.setup H * record.normalization) (lossRate l η) path

include ht space rt f in
theorem LedgerAt.observe (a : LedgerAt S X M ξ Z μ₁ H₁ H₃ D β η n) :
    Nonempty (CommonHistory S X M ξ Z μ₁ H₁ H₃ D β η n) := by
  have hue := all_channels a.pre.1 ht a.plan le_rfl a.steps
  obtain ⟨P,q⟩ := Slot.observed_failures a.pre.1 (Slice.rate_pos _).le space S.setup.pos f.2.1
    rt a.plan le_rfl hue a.exits
  exact ⟨⟨a,P,q⟩⟩

include ht w₀ z₁ space x₀ h₁ f rt in
theorem observed_range (hl : 2 ≤ l.val) (pair : Paired S X h r η) (P : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j → Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H D, 0 < H ∧ ∀ᶠ β : ℝ in atTop,
      ∀ n : ℕ, 0 < n → Nonempty (CommonHistory S X M ξ Z μ₁ H₁ H D β η n) := by
  filter_upwards [pair.ranges hl P] with j y M m b
  obtain ⟨H,D,F₀,a,g⟩ := y M m b
  refine ⟨H,D,a,?_⟩
  filter_upwards [g] with β y n hi
  obtain ⟨_,op,track⟩ := y
  obtain ⟨w⟩ := keep ht w₀ z₁ space x₀ h₁ f hl pair op (track n) hi
  exact w.observe ht space f rt

#print axioms CommonHistory
#print axioms LedgerAt.observe
#print axioms observed_range
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
