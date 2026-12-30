import WSignedTube
import WilsonIntrinsic
/-! Uncut exit comparison for parallel squares with arbitrary transverse offset. -/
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

def CommonHistory.offsetPair :=
  let F := Slot.Panel.single (squareLoop x j q a)
  let G := Slot.Panel.single (squareLoop y j q a)
  (Real.exp (selfRate F m.path) : ℂ) * (Real.exp (selfRate G m.path) : ℂ) *
    Torus.expectation (m.record.z 0).coupling k
      (fun V => (squareLoop x j q a).value V * (squareLoop y j q a).value V)

def CommonHistory.offsetTube :=
  let F := Slot.Panel.single (squareLoop x j q a)
  let G := Slot.Panel.single (squareLoop y j q a)
  rescaled (F.combine G) m.path
    ((Real.exp (selfRate F m.path) : ℂ) * (Real.exp (selfRate G m.path) : ℂ))
    m.record.normalization

theorem CommonHistory.offset_cancel :
    relative (m.record.z 0).coupling k (squareLoop x j q a) (squareLoop y j q a) =
      m.offsetPair x j q a y / (m.tilted x j q a * m.tilted y j q a) := by
  unfold relative shapeMean offsetPair tilted
  dsimp only
  exact ratio_rescale _ _ _ _ _ (by simp) (by simp)

set_option maxHeartbeats 780000 in
include w op hi diff size hj hq sj sq half sep in
theorem CommonHistory.offset_comparison :
    ‖m.offsetPair x j q a y - m.offsetTube x j q a y‖ ≤
      Real.exp θ * exitPrice S.setup H₃ η β * zoom ((m.record.z 0).grid z).val u ^ θ := by
  have r : u < ((m.record.z 0).grid z).val := by
    have p := ((m.record.z 0).grid z).pos
    omega
  have b := m.ceiling op j a hj
  have p := (op.active β le_rfl n hi).2.1.live
  have f := (matched_squares w.funds m.path rfl w.panels (m.active op)
    w.dilation (m.coupling op) x y j q z a diff size hj hq
    sj sq r sep b op.live).1
  have t := pair_unrestricted _ m.path _
    (Slot.Panel.combine_valid _ _ (Slot.Panel.single_valid _) (Slot.Panel.single_valid _))
    f p m.record.exactZ m.record.positive
  rw [product_square,joint_factor,lag_exp _ r,mul_div_assoc] at t
  refine t.trans ?_
  conv_rhs => rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (m.accrued_bound w op (b.step (m.fine_pos op)))
    (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (zero_le_one.trans (zoom_one r)) _))

#print axioms CommonHistory.offset_comparison

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
