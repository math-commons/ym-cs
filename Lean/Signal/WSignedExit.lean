import WSignedOffset
/-! Combine conditional and unmarked errors without taking absolute values of the constant term. -/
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

variable (op : Late S.setup M H₁ H₂ η β θ I₀ d)
    (hi : I₀ ≤ n) (x : Site (m.record.z 0).grid) (j q : Axis) (a : ℕ)
    (diff : j ≠ q) (size : 0 < a)
    (hj : 2*a ≤ ((m.record.z 0).grid j).val)
    (hq : 2*a ≤ ((m.record.z 0).grid q).val)


variable (y : Site (m.record.z 0).grid) (z : Axis) (sj : z ≠ j) (sq : z ≠ q) (u : ℕ)
    (half : 2*u ≤ ((m.record.z 0).grid z).val)
    (sep : u ≤ (y z - x z).valMinAbs.natAbs)

def CommonHistory.angularComparison (v : ℂ) (E : ℝ) :=
  ∀ r : AngleSlot (m.record.z n).grid → ℝ, ‖r‖ ≤ S.setup.c →
    m.record.J.a (expPoint S.setup.t r) ≠ 0 ∧
    ‖jointRatio (Slot.Panel.single (squareLoop x j q a)) m.path
      (Slot.Panel.single (squareLoop y j q a)) r - v‖ ≤ E

set_option maxHeartbeats 750000 in
include w op hi diff size hj hq sj sq half sep in
theorem CommonHistory.offset_error {v : ℂ} {E : ℝ} (e : 0 ≤ E)
    (h : m.angularComparison x j q a y v E) :
    ‖m.offsetPair x j q a y - v‖ ≤ 4 * E +
      (Real.exp θ * zoom ((m.record.z 0).grid z).val u ^ θ + ‖v‖) * exitPrice S.setup H₃ η β := by
  have p := (op.active β le_rfl n hi).2.1.live
  let F := Slot.Panel.single (squareLoop x j q a)
  let G := Slot.Panel.single (squareLoop y j q a)
  have ok := Slot.Panel.combine_valid F G (Slot.Panel.single_valid _) (Slot.Panel.single_valid _)
  have t := rescaled_error (F.combine G) m.path
    ((Real.exp (selfRate F m.path) : ℂ) * (Real.exp (selfRate G m.path) : ℂ))
    v ok p e m.record.exactZ m.record.positive m.record.paid h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (m.offsetTube x j q a y) _).trans
    ((add_le_add (m.offset_comparison w op hi x j q a diff size hj hq y z sj sq u half sep) t).trans ?_)
  have r := mul_le_mul_of_nonneg_left (m.accrued_bound w op op.live) (norm_nonneg v)
  linarith only [r]

#print axioms CommonHistory.offset_error

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
