import WSignedRatio
import WSignalSquare
import WilsonLattice
/-! The two marked estimates on one common history. -/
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

open Slot Slot.Signal
variable {R r : ℕ}
    (big : (l.val:ℝ)^n ≤ R) (inside : r < R)
    (lag : Lag (Panel.single (squareLoop x j q a)) (Panel.single (squareLoop y j q a))
      l n (rateOut S.setup.s₂) r)

include w op hi diff size hj hq big inside lag in
lemma CommonHistory.gram :
    |gramAt m.path x y j q a| ≤
      cap a S.setup.s₂ S.setup.ε (β*l.val^n) (Slot.budget S.setup H₁ H₂)
         (rateOut S.setup.s₂) R r / 2 := by
  rw [← m.base]
  have ready := m.active op _ le_rfl _ hi
  exact square_gram m.path x y j q a diff size hj hq (Slice.rate_pos _)
    big inside lag ready.1 (budget_pos S.setup H₁ H₂).le S.setup.room.live
    (YMCS.Marked.XJ.Match.Compatible.chart_small S.setup).le w.dilation ready.2.1
    (m.available w op.active hi)

include w op hi diff size hj hq big inside lag in
lemma CommonHistory.angle {H₀ : ℝ}
    (h : cap a S.setup.s₂ S.setup.ε (β*l.val^n) (Slot.budget S.setup H₁ H₂)
      (rateOut S.setup.s₂) R r ≤ H₀) (c : coefficient d * H₀ ≤ 1) :
    m.angularComparison x j q a y (Signal.main (gramAt m.path x y j q a))
      (Signal.fee a n d S.setup.s₂ S.setup.ε (Slot.budget S.setup H₁ H₂)
        (β*l.val^n) β S.setup.c (rateOut S.setup.s₂) H₀) := by
  have ready := m.active op _ le_rfl _ hi
  have e := square_expansion m.path x y j q a diff size hj hq (Slice.rate_pos _)
    big inside lag ready.1 (budget_pos S.setup H₁ H₂).le S.setup.room.live
    (YMCS.Marked.XJ.Match.Compatible.chart_small S.setup).le w.dilation ready.2.1
    (m.available w op.active hi) (H₀:=H₀)
  rw [← m.base] at h ⊢
  have t := e h c
  unfold angularComparison
  convert t using 5
  all_goals first | rfl | rw [m.record.scale]
#print axioms CommonHistory.gram
#print axioms CommonHistory.angle

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
