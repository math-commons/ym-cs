import WilsonLive
/-!
# Uncut normalization of the terminal exceptional set on the selected ledger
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

def exceptional (M : Shape) (S₀ : ℝ) := {Y : Field M | S₀ < YMCS.Torus.energy Y}

lemma exceptional_visible (M : Shape) (S₀ : ℝ) : MeasurableSet (exceptional M S₀) :=
  measurableSet_lt measurable_const YMCS.Torus.energy_continuous.measurable

def terminalLog (p : Setup l τ k) (M : Shape) (D H β S₀ : ℝ) :=
  offsetPrice p H + gradient (response p) p.t₀ (grading p D) * (Forest.count M / β^3) * β -
    (p.t₀*β*S₀ - Forest.treePrice M β p.C 0 D)/2

variable {z : ℕ → Level} {book : Ledger z} {I J : Laws (z n).grid} {T : Profile (z n).grid}
    (path : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k n (z n) I J T)
    (op : Prepared p (z n).grid h r η D F₀ (z n).coupling bgt)
    (bal : book.Balanced p.s₂ p.t p.L p.T n)
    (cal : CapReturn l p.C₂ p.C₃ H₃ book k n J)
    (en : Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) path)
    (ball : Schedule.every (BallTest p.C p.c₀ p.t₀) path)

include path op bal cal en ball in
theorem terminal_normalized (hi : 0 < n) (S₀ : ℝ) :
    Slot.PairSum.badMass (exceptional (z n).grid S₀) J.a / ‖(original z k).trace‖ ≤
      Real.exp (terminalLog p (z n).grid D H₃ (z n).coupling S₀) := by
  have q := op.tuned
  unfold Tuned at q
  have a := Door.terminal_live path S₀ hi q.admissible q.volume op.periods
    (path.last en) op.price q.size ball
  change Slot.PairSum.badMass (exceptional (z n).grid S₀) J.a / (original z k).scale J ≤ _ at a
  rw [read_mass bal le_rfl p.room.live.le p.room.strict path.run] at a
  have b := two_ratios (Combined.Axial.mass_pos ..) cal.1.1 (cal.2 n le_rfl) a
  rw [compactPrice,transportPrice,sub_self,mul_zero,add_zero,q.constant,q.slope,q.volume] at b
  exact b.trans_eq (congrArg Real.exp (by unfold terminalLog offsetPrice; ring))

#print axioms exceptional_visible
#print axioms terminal_normalized
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
