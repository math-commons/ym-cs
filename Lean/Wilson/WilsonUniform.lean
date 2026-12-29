import WilsonArea
/-!
# One common schedule with quantitative area price and contact control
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


def CommonHistory.RegularSquares (h : ℕ) (A ε θ : ℝ) :=
    m.AllSides h A ε ∧ m.UncutWindow θ ∧
    ∀ (x : Site (m.record.z 0).grid) (j q : Axis) (a : ℕ), j ≠ q → 0 < a →
    2*a ≤ ((m.record.z 0).grid j).val → 2*a ≤ ((m.record.z 0).grid q).val →
    ∀ z : Axis, z ≠ j → z ≠ q → ∀ (rev : Bool) (u : ℕ),
    2*u ≤ ((m.record.z 0).grid z).val →
    ‖m.pair x j q a z rev u‖ ≤ 5*Real.exp θ * zoom ((m.record.z 0).grid z).val u ^ θ

include w in
theorem CommonHistory.regular (op : Late S.setup M H₁ H₂ η β θ I₀ d)
    (hi : I₀ ≤ n) (small : θ < 1) {A ε : ℝ} (s : m.AllSides h A ε)
    (p : exitPrice S.setup H₃ η β ≤ 1) : m.RegularSquares h A ε θ := by
  refine ⟨s,m.uncut_window w op hi small p,?_⟩
  intro x j q a diff size hj hq z sj sq rev u half
  refine (m.pair_major w op hi x j q a diff size hj hq z sj sq rev u half).trans ?_
  have t := ((m.record.z 0).grid z).pos
  have r : u < ((m.record.z 0).grid z).val := by omega
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [p])
    (Real.exp_pos _).le) (Real.rpow_nonneg (zero_le_one.trans (zoom_one r)) _)

#print axioms CommonHistory.RegularSquares
#print axioms CommonHistory.regular
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
