import LoopMarkedCoverTestsSquares
import LoopMarkedPanelScheme
/-!
# The selected chart budget and both tests have independent thresholds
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

lemma budget_pos (p : Setup l τ k) (H₁ H₂ : ℝ) :
    0 < Slot.budget p H₁ H₂ := by
  rw [Slot.budget,Slot.stationaryFee]
  exact mul_pos (exp_pos _) (mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr
    (mul_pos zero_lt_two p.pos))) (Slot.interval_positive p _))

lemma eventual_tests (p : Setup l τ k) (H₁ H₂ : ℝ) (d : ℕ+) (h : 2 ≤ l.val)
    (c : 2 ≤ d.val) :
    ∃ i₀ : ℕ, ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, i₀ ≤ n →
      Slot.PairSum.Range p.s₂ p.ε (Slot.budget p H₁ H₂) β (rateOut p.s₂) d n := by
  let σ := rateOut p.s₂
  let w := Slot.budget p H₁ H₂
  obtain ⟨β₁,i₁,a⟩ := eventually_room p.s₂ p.ε w (σ/2) (Slot.PairSum.offset (2*σ) (σ/2) σ)
    4 d h c
  obtain ⟨β₂,i₂,b⟩ := eventually_room p.s₂ p.ε w σ (Slot.PairSum.offset 0 σ σ) 2 d h c
  refine ⟨max i₁ i₂,?_⟩
  filter_upwards [late_coupling p,eventually_ge_atTop β₁,
    eventually_ge_atTop β₂] with β g u v n q
  exact ⟨g,a β u n ((le_max_left _ _).trans q),b β v n ((le_max_right _ _).trans q)⟩

#print axioms budget_pos
#print axioms eventual_tests
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection

