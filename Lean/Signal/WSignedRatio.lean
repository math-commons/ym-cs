import WSignedExit
/-! Independent one-loop normalizers and the error in the centered uncut ratio. -/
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

lemma quotient_error {X Y Z v : ℂ} {ε : ℝ} (t : ε ≤ 1/2)
    (a : ‖X-1‖ ≤ ε) (b : ‖Y-1‖ ≤ ε) :
    ‖Z / (X*Y) - v‖ ≤ 4*(‖Z-v‖ + 3*ε*‖v‖) := by
  have h := half_lower (a.trans t)
  have g := half_lower (b.trans t)
  have r : X*Y ≠ 0 := mul_ne_zero (norm_pos_iff.mp (by linarith : 0 < ‖X‖))
    (norm_pos_iff.mp (by linarith : 0 < ‖Y‖))
  have m : ‖X*Y - 1‖ ≤ 3*ε := by
    rw [show X*Y-1 = X*(Y-1)+(X-1) by ring]
    have i := norm_le_norm_sub_add X 1
    rw [norm_one] at i
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have w : ‖X‖ * ‖Y-1‖ ≤ 2*ε :=
      mul_le_mul (by linarith) b (norm_nonneg _) (by norm_num)
    linarith only [w,a]
  rw [div_sub' r]
  refine (both_lower h g).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub _ v _).trans (add_le_add le_rfl ?_)) (by norm_num))
  rw [norm_sub_rev,← sub_one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right m (norm_nonneg _)

def transferError (E ε θ H η β : ℝ) (P : Setup l τ k) (S u : ℕ) :=
  16 * E + 4 * (Real.exp θ * zoom S u ^ θ + 3) * exitPrice P H η β + 36 * ε

set_option maxHeartbeats 850000 in
include w op hi diff size hj hq sj sq half sep in
theorem CommonHistory.ratio_error {v : ℂ} {E ε : ℝ} (l : ε ≤ 1/2)
    (hx : ‖m.tilted x j q a-1‖ ≤ ε) (hy : ‖m.tilted y j q a-1‖ ≤ ε)
    (h : m.angularComparison x j q a y v E) (b : ‖v‖ ≤ 3) :
    ‖relative (m.record.z 0).coupling k (squareLoop x j q a) (squareLoop y j q a) - v‖ ≤
      transferError E ε θ H₃ η β S.setup ((m.record.z 0).grid z).val u := by
  have c : 0 ≤ E := (norm_nonneg _).trans
    (h 0 (by rw [norm_zero];exact S.setup.room.live.le)).2
  have g := m.offset_error w op hi x j q a diff size hj hq y z sj sq u half sep c h
  rw [m.offset_cancel]
  refine (quotient_error l hx hy).trans ?_
  have t : 0 ≤ exitPrice S.setup H₃ η β := by unfold exitPrice unitPrice; positivity
  have e := (norm_nonneg _).trans hx
  unfold transferError
  linarith only [g,mul_le_mul_of_nonneg_right b t,mul_le_mul_of_nonneg_left b e]

#print axioms CommonHistory.ratio_error

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
