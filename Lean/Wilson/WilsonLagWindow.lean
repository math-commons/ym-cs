import WilsonLagBound
/-!
# Uncut time smearing and simultaneous control of the entire contact window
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


lemma exitPrice_nonneg (p : Setup l τ k) (H η β : ℝ) :
    0 ≤ exitPrice p H η β := mul_nonneg (unitPrice_pos _ _).le (Real.exp_pos _).le

lemma averaged_major {S m : ℕ} {K : ℝ} (s : 0 < S) (e : 0 ≤ K)
    (lo : 0 ≤ θ) (lt : θ < 1) (c : ℕ → ℂ)
    (h : ∀ u, 2*u ≤ S → ‖c u‖ ≤ K * zoom S u ^ θ) (p : 2*(m-1) ≤ S) :
    (∑ u ∈ Finset.range m, ‖c u‖) / S ≤ K * tailMass θ S m := by
  have y := sum_le_sum (s:=Finset.range m)
    (fun u z => h u (show 2*u ≤ S by have := mem_range.mp z; omega))
  rw [← mul_sum] at y
  refine (div_le_div_of_nonneg_right y (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (strip_average lo lt s m) e

include w op hi diff size hj hq sj sq in
theorem CommonHistory.pair_window {b : ℕ} (small : θ < 1)
    (h : 2*(b-1) ≤ ((m.record.z 0).grid z).val) :
    (∑ u ∈ Finset.range b, ‖m.pair x j q a z rev u‖) / ((m.record.z 0).grid z).val ≤
      (4+exitPrice S.setup H₃ η β)*Real.exp θ * tailMass θ ((m.record.z 0).grid z).val b :=
  averaged_major ((m.record.z 0).grid z).pos
    (mul_nonneg (add_nonneg (by norm_num) (exitPrice_nonneg _ _ _ _)) (Real.exp_pos _).le)
    op.live small _ (m.pair_major w op hi x j q a diff size hj hq z sj sq rev) h

include w op hi diff size hj hq sj sq in
theorem CommonHistory.comparison_window {b : ℕ} (small : θ < 1)
    (h : 2*(b-1) ≤ ((m.record.z 0).grid z).val) :
    (∑ u ∈ Finset.range b, ‖m.pair x j q a z rev u - m.tubePair x j q a z rev u‖) /
      ((m.record.z 0).grid z).val ≤
      Real.exp θ * exitPrice S.setup H₃ η β * tailMass θ ((m.record.z 0).grid z).val b :=
  averaged_major ((m.record.z 0).grid z).pos
    (mul_nonneg (Real.exp_pos _).le (exitPrice_nonneg _ _ _ _))
    op.live small (fun u => m.pair x j q a z rev u - m.tubePair x j q a z rev u)
    (m.pair_comparison w op hi x j q a diff size hj hq z sj sq rev) h

#print axioms averaged_major
#print axioms CommonHistory.pair_window
#print axioms CommonHistory.comparison_window
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
