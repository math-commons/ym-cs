import WilsonIntrinsic
/-!
# Two-sided denominator control and a history-free lag estimate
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


variable {A ε : ℝ} (reg : m.RegularSquares h A ε θ)
    (short : ε + A*sideRatio l h n a ^ 2 ≤ 1/2)

include reg short diff size hj hq in
lemma CommonHistory.above :
    1/2 ≤ ‖m.tilted x j q a‖ := half_lower ((reg.1 x j q a diff size hj hq).trans short)

include reg short diff size hj hq in
theorem CommonHistory.nonvanishing :
    shapeMean (m.record.z 0).coupling k (squareLoop x j q a) ≠ 0 := by
  intro e
  have r := m.above x j q a diff size hj hq reg short
  unfold tilted at r
  dsimp only at r
  unfold shapeMean at e
  rw [e,mul_zero,norm_zero] at r
  norm_num at r

include reg short diff size hj hq sj sq half in
theorem CommonHistory.relative_bound :
    ‖m.ratio x j q a z rev u‖ ≤
      20*Real.exp θ * zoom ((m.record.z 0).grid z).val u ^ θ := by
  rw [m.cancel]
  refine (both_lower (m.above x j q a diff size hj hq reg short)
    (m.above (lagSite x z rev u) j q a diff size hj hq reg short)).trans ?_
  exact (mul_le_mul_of_nonneg_left (reg.2.2 x j q a diff size hj hq z sj sq rev u half)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

#print axioms CommonHistory.above
#print axioms CommonHistory.nonvanishing
#print axioms CommonHistory.relative_bound
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
