import WSignedDirect
/-! The original normalized expectation satisfies the local and distant pair tests. -/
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


set_option maxHeartbeats 720000 in
include w op hi size side₀ side₁ costs cut in
theorem CommonHistory.four :
    PairTest (m.record.z 0).grid (m.record.z 0).coupling k a δ A B
      (fun x y => gramAt m.path x y 0 1 a) := by
  have pos := costs.trial
  have h := ((m.record.z 0).grid 2).pos
  constructor
  · intro x y u half sep
    have e := m.temporal w op hi x a size costs side₀ side₁ y u half sep
    exact (le_abs_self _).trans (by linarith only [e,abs_nonneg (gramAt m.path x y 0 1 a)])
  · intro x y u half sep late
    exact (m.resolved w op hi x a size costs cut side₀ side₁ y u half sep late).trans
      (by linarith only [sq_nonneg A])
  intro x y u half sep late far
  refine smaller (m.resolved w op hi x a size costs cut side₀ side₁ y u half sep late) ?_
  rcases far with t|t
  · have e := m.temporal w op hi x a size costs side₀ side₁ y u half sep
    have v := costs.distant u (by omega) t
    linarith only [e,v,pos]
  · let r := ((m.record.z 0).grid 2).val / 8
    have v : r < ((m.record.z 0).grid 2).val := by unfold r;omega
    have g := m.gram w op hi x 0 1 a (by decide) size side₀ side₁ y (large_side m.path 2) v
      (Signal.lateral (rateOut S.setup.s₂) x y side₀ t (Slice.rate_pos _) l n)
    have j := (costs.all r v).trans (costs.distant r v (by unfold r; omega))
    linarith only [g,j,pos]

#print axioms CommonHistory.four

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
