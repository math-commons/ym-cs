import WilsonSingle
/-!
# Price for deviation from the trivial holonomy, with only a stationary estimate left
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


def CommonHistory.stationaryTest (H₂ : ℝ) (d : ℕ+) (S₀ ε : ℝ) :=
  let p := S.setup
  let σ := rateOut p.s₂
  let F := Slot.Panel.single (squareLoop x j q a)
  Calm F m.path
    (noise (squareLoop x j q a).word.length p.s₂ p.ε (Slot.budget p H₁ H₂)
      (m.record.z 0).coupling (m.record.z n).coupling d (σ/2) (2*σ) 4 σ)
    (exceptional (m.record.z n).grid S₀) ε

set_option maxHeartbeats 540000 in
include w op hi diff size hj hq in
theorem CommonHistory.center {ε : ℝ} (u : 0 ≤ ε) (t : m.stationaryTest x j q a H₂ d S₀ ε) :
    ‖m.tilted x j q a - 1‖ ≤
      4*ε + (Real.exp θ+1) *
        (exitPrice S.setup H₃ η β + Real.exp (terminalLog S.setup M D H₃ β S₀)) := by
  have y := uncut_square_response w.funds m.path rfl w.panels (m.active op) w.dilation
    (m.coupling op) x j q a diff size hj hq hi m.record.exactZ m.record.positive
    m.record.paid t u (exceptional_visible _ _)
  dsimp only at y
  rw [funext (Slot.Panel.single_fn (squareLoop x j q a))] at y
  have c := m.single op x j q a hj
  have f := m.fine_pos op
  have g := Real.exp_le_exp.mpr (c.solo f op.live)
  have c₁ := mul_le_mul g (m.accrued_bound w op (c.step f))
    (div_nonneg (accrued_nonneg m.path _) m.record.positive.le) (Real.exp_pos _).le
  have c₂ := mul_le_mul (add_le_add g (le_refl 1)) (m.record.tail S₀)
    (div_nonneg (integral_nonneg fun _ => norm_nonneg _) m.record.positive.le) (by positivity)
  exact y.trans ((add_le_add (add_le_add (add_le_add c₁ le_rfl) c₂)
    (m.accrued_bound w op op.live)).trans_eq (by ring))

#print axioms CommonHistory.stationaryTest
#print axioms CommonHistory.center
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
