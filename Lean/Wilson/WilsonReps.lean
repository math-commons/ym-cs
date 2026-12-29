import WilsonBall
/-!
# Actual uncut single-square error from small terminal representatives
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


include w op hi diff size hj hq in
theorem CommonHistory.deterministic {B S₀ : ℝ}
    (g : SmallReps S.setup.t S.setup.c B (exceptional M S₀)) :
    m.stationaryTest x j q a H₂ d S₀
      (Real.exp θ - 1 + Slot.PairSum.variation (squareLoop x j q a).word.length l (Slot.budget S.setup H₁ H₂) n B) := by
  haveI nz : NeZero (squareLoop x j q a).word.length := ⟨by rw [side_length]; omega⟩
  have u := (op.active β le_rfl n hi).2.1.live
  have mm : Slot.Multiplicity (Slot.Panel.single (squareLoop x j q a)).origin
      (fun u => directionAt j q a u.val) 4 :=
    fun i z => (square_multi x j q a diff hj hq i z).trans (by norm_num)
  have y := m.available w op.active hi _ _ (Slot.Panel.single_valid _) _ mm
  exact calm_ball m.path (squareLoop x j q a) S.setup.room.live
    (YMCS.Marked.XJ.Match.Compatible.chart_small S.setup).le u (budget_pos _ _ _).le
    (m.fine_pos op) (m.coupling op) y (m.single op x j q a hj) (by rw [m.record.last]; exact g)

include w op hi diff size hj hq in
theorem CommonHistory.from_reps {B S₀ : ℝ}
    (g : SmallReps S.setup.t S.setup.c B (exceptional M S₀)) :
    ‖m.tilted x j q a - 1‖ ≤
      4*(Real.exp θ - 1 + Slot.PairSum.variation (4*a) l (Slot.budget S.setup H₁ H₂) n B) +
        (Real.exp θ+1) * (exitPrice S.setup H₃ η β +
        Real.exp (terminalLog S.setup M D H₃ β S₀)) := by
  have r := m.deterministic w op hi x j q a diff size hj hq g
  have k := m.center w op hi x j q a diff size hj hq (add_nonneg
    (sub_nonneg.mpr (Real.one_le_exp op.live)) (variation_nonneg _ _ _ _ _)) r
  rwa [side_length] at k

#print axioms CommonHistory.deterministic
#print axioms CommonHistory.from_reps
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
