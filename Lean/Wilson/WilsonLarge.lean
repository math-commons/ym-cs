import WilsonDiscount
/-!
# Common depths and absolute window bounds for the uncut insertions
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
variable {I₀ : ℕ} {d : ℕ+} {θ : ℝ}
    (w : WindowSetup S X ξ Z μ₁ H₁ H₂ η I₀ d)
    (m : CommonHistory S X M ξ Z μ₁ H₁ H₃ D β η n)


include w in
theorem WindowSetup.effective (h : 0 < θ) (s : 0 < S₀) {ε : ℝ} (e : 0 < ε) (P : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j → Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H D, 0 < H ∧ ∀ᶠ β : ℝ in atTop,
      Late S.setup M H₁ H₂ η β θ I₀ d ∧ exitPrice S.setup H η β ≤ ε ∧
      Real.exp (terminalLog S.setup M D H β S₀) ≤ ε ∧
      ∀ n : ℕ, 0 < n → Nonempty (CommonHistory S X M ξ Z μ₁ H₁ H D β η n) := by
  filter_upwards [w.actual P] with j u
  intro M a b
  obtain ⟨H,D,v,x⟩ := u M a b
  refine ⟨H,D,v,?_⟩
  filter_upwards [w.late M h,exit_small S.setup H w.rates e,terminal_small S.setup M D H s e,
    x] with β c f g i
  exact ⟨c,f,g,i⟩

def CommonHistory.UncutWindow (θ : ℝ) : Prop :=
  ∀ (x : Site (m.record.z 0).grid) (j q : Axis) (a : ℕ), j ≠ q → 0 < a →
    2*a ≤ ((m.record.z 0).grid j).val → 2*a ≤ ((m.record.z 0).grid q).val →
    ∀ z : Axis, z ≠ j → z ≠ q → ∀ (rev : Bool) (b : ℕ),
    2*(b-1) ≤ ((m.record.z 0).grid z).val →
    (∑ u ∈ Finset.range b, ‖m.pair x j q a z rev u‖) / ((m.record.z 0).grid z).val ≤
      5*Real.exp θ * tailMass θ ((m.record.z 0).grid z).val b

include w in
theorem CommonHistory.uncut_window (op : Late S.setup M H₁ H₂ η β θ I₀ d) (hi : I₀ ≤ n)
    (lt : θ < 1) (pr : exitPrice S.setup H₃ η β ≤ 1) :
    m.UncutWindow θ := by
  intro x j q a diff size hj hq z sj sq rev b hb
  refine (m.pair_window w op hi x j q a diff size hj hq z sj sq rev lt hb).trans ?_
  have t := sub_pos.mpr lt
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.exp_pos _).le) (by unfold tailMass; positivity)
  linarith only [pr]

#print axioms WindowSetup.effective
#print axioms CommonHistory.UncutWindow
#print axioms CommonHistory.uncut_window
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
