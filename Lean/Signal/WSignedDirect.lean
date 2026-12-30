import WSignedPair
/-! The temporal bound includes contact and resolves the main term beyond the discarded band. -/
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


open Slot Slot.Signal
variable {ε δ : ℝ}
    (costs : Prices S.setup (Slot.budget S.setup H₁ H₂) η H₃ β θ ε δ A B C d n
      ((m.record.z 0).grid 2).val a)
    (cut : ∀ x, ‖m.tilted x 0 1 a - 1‖ ≤ ε)
    (side₀ : 2*a ≤ ((m.record.z 0).grid 0).val)
    (side₁ : 2*a ≤ ((m.record.z 0).grid 1).val)
variable (y : Site (m.record.z 0).grid) (u : ℕ)
    (half : 2*u ≤ ((m.record.z 0).grid 2).val)
    (sep : u ≤ (y 2-x 2).valMinAbs.natAbs)
    (late : δ^2*((m.record.z 0).grid 2).val ≤ (u:ℝ))

include w op hi size side₀ side₁ costs in
lemma CommonHistory.temporal :
    ∀ u : ℕ, 2*u ≤ ((m.record.z 0).grid 2).val → u ≤ (y 2-x 2).valMinAbs.natAbs →
    |gramAt m.path x y 0 1 a| ≤
      B*(1+Real.log (zoom ((m.record.z 0).grid 2).val u))/2 := by
  intro u half sep
  have e := ((m.record.z 0).grid 2).pos
  have t : u < ((m.record.z 0).grid 2).val := by omega
  have r := m.gram w op hi x 0 1 a (by decide) size side₀ side₁ y (large_side m.path 2) t
    (Signal.normal (rateOut S.setup.s₂) x y sep (Slice.rate_pos _) l n a)
  exact r.trans (div_le_div_of_nonneg_right (costs.all u t) (by norm_num))

set_option maxHeartbeats 740000 in
include w op hi size side₀ side₁ costs cut half sep late in
lemma CommonHistory.resolved :
    ‖relative (m.record.z 0).coupling k (squareLoop x 0 1 a) (squareLoop y 0 1 a) -
      Signal.main (gramAt m.path x y 0 1 a)‖ ≤ A^2/200 := by
  have e := ((m.record.z 0).grid 2).pos
  have t : u < ((m.record.z 0).grid 2).val := by omega
  have c := costs.active u t late
  have r := m.angle w op hi x 0 1 a (by decide) size side₀ side₁ y (large_side m.path 2) t
    (Signal.normal (rateOut S.setup.s₂) x y sep (Slice.rate_pos _) l n a) ((costs.all u t).trans c) costs.coeff
  have b := m.temporal w op hi x a size costs side₀ side₁ y u half sep
  exact (m.ratio_error w op hi x 0 1 a (by decide) size side₀ side₁ y 2 (by decide)
    (by decide) u half sep costs.small (cut x) (cut y) r
      (main_bound (by linarith only [b,c,costs.cap_one]))).trans (costs.error _ t late)

#print axioms CommonHistory.temporal
#print axioms CommonHistory.resolved

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
