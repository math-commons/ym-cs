import WilsonLagCompare
/-!
# An integrable physical bound including zero separation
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

variable (op : Late S.setup M H₁ H₂ η β θ I₀ d)
    (hi : I₀ ≤ n) (x : Site (m.record.z 0).grid) (j q : Axis) (a : ℕ)
    (diff : j ≠ q) (size : 0 < a)
    (hj : 2*a ≤ ((m.record.z 0).grid j).val)
    (hq : 2*a ≤ ((m.record.z 0).grid q).val)

variable (z : Axis) (sj : z ≠ j) (sq : z ≠ q) (rev : Bool)
    (u : ℕ) (half : 2*u ≤ ((m.record.z 0).grid z).val)


set_option maxHeartbeats 520000 in
include w op hi diff size hj hq sj sq half in
lemma CommonHistory.tube_major :
    ‖m.tubePair x j q a z rev u‖ ≤
      4 * Real.exp θ * zoom ((m.record.z 0).grid z).val u ^ θ := by
  have r : u < ((m.record.z 0).grid z).val := by
    have p := ((m.record.z 0).grid z).pos
    omega
  have c := m.ceiling op j a hj
  have ready := m.active op _ le_rfl _ hi
  have g := (budget_pos S.setup H₁ H₂).le
  have b := (YMCS.Marked.XJ.Match.Compatible.chart_small S.setup).le
  have v := tube_control m.path x j q z a diff size hj hq sj sq (Slice.rate_pos _)
      ready.1 g S.setup.room.live b w.dilation ready.2.1 (m.available w op.active hi)
      rev m.record.positive m.record.paid half
  rw [mul_assoc,← lag_exp _ r]
  exact v.trans (mul_le_mul_of_nonneg_left
    (c.bound r g ready.1.cut (m.fine_pos op) (m.coupling op) b) (by norm_num))

include w op hi diff size hj hq sj sq half in
theorem CommonHistory.pair_major :
    ‖m.pair x j q a z rev u‖ ≤
      ((4+exitPrice S.setup H₃ η β)*Real.exp θ) *
        zoom ((m.record.z 0).grid z).val u ^ θ := by
  refine (norm_le_norm_sub_add _ (m.tubePair x j q a z rev u)).trans ?_
  exact (add_le_add (m.pair_comparison w op hi x j q a diff size hj hq z sj sq rev u half)
    (m.tube_major w op hi x j q a diff size hj hq z sj sq rev u half)).trans_eq (by ring)

#print axioms CommonHistory.tube_major
#print axioms CommonHistory.pair_major
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
