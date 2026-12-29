import WilsonNormalize
/-!
# Every first exit controlled on the same calibrated Wilson schedule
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

variable {z : ℕ → Level} {book : Ledger z} {I J : Laws (z n).grid} {T : Profile (z n).grid}
    (path : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k n (z n) I J T)
    (op : Prepared p (z n).grid h r η D F₀ (z n).coupling bgt)
    (bal : book.Balanced p.s₂ p.t p.L p.T n)
    (cal : CapReturn l p.C₂ p.C₃ H₃ book k n J)
    (en : Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) path)
    (ball : Schedule.every (BallTest p.C p.c₀ p.t₀) path)

include ht path op bal cal en ball in
theorem all_exits (hl : 2 ≤ l.val)
    (ler : r ≤ p.r₀) (hr : 0 < r)
    (hit : Slot.PairSum.Tunnel l p.t p.c p.r₀ r h)
    (test : Schedule.admits p.r₀ p.r₀ path)
    (pos : ∀ i < n, 0 ≤ (z i).coupling) :
    Door.AllFailures (unitPrice p H₃ * ‖(original z k).trace‖) (lossRate l η) path := by
  have q := op.tuned
  unfold Tuned at q
  have size : boxSize (z n) ≤ Forest.count (z n).grid :=
    div_le_self (Forest.count_pos _).le (one_le_pow₀ q.size)
  have a := Door.evidence path hl ht hr.le ler hit op.price op.returns op.above op.tall size test ball
  exact Door.scheduled path p.p₃ bal p.room.live p.room.strict q cal le_rfl le_rfl rfl
    op.periods en pos a

#print axioms all_exits
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
