import WSignedGram
import WSignedPayable
import WSignedLateral
/-! Finite pair tests and their normalization. -/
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

structure PairTest (N : Shape) (β : ℝ) (k : ℤ) (a : ℕ) (δ A B : ℝ)
    (Q : Site N → Site N → ℝ) : Prop where
  near : ∀ (x y : Site N) (u : ℕ), 2*u ≤ (N 2).val → u ≤ (y 2-x 2).valMinAbs.natAbs →
    Q x y ≤ B*(1+Real.log (zoom (N 2).val u))
  direct : ∀ (x y : Site N) (u : ℕ), 2*u ≤ (N 2).val → u ≤ (y 2-x 2).valMinAbs.natAbs →
    δ^2*(N 2).val ≤ (u:ℝ) →
    ‖relative β k (squareLoop x 0 1 a) (squareLoop y 0 1 a) - Signal.main (Q x y)‖ ≤ A^2/100
  remote : ∀ (x y : Site N) (u : ℕ), 2*u ≤ (N 2).val → u ≤ (y 2-x 2).valMinAbs.natAbs →
    δ^2*(N 2).val ≤ (u:ℝ) →
    ((N 2).val ≤ 8*(u+1) ∨ (N 2).val/8+a ≤ (y 0-x 0).valMinAbs.natAbs) →
    ‖relative β k (squareLoop x 0 1 a) (squareLoop y 0 1 a) - 1‖ ≤ A^2/100

lemma main_dist (q : ℝ) : ‖Signal.main q-1‖ = 3/2*q^2 := by
  rw [Signal.main,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  positivity

lemma main_bound {q : ℝ} (v : |q| ≤ 1) : ‖Signal.main q‖ ≤ 3 := by
  refine (norm_le_norm_sub_add _ 1).trans ?_
  rw [main_dist,norm_one]
  nlinarith only [show q^2 ≤ 1^2 by rw [← sq_abs];gcongr]

lemma smaller {q : ℝ} {z : ℂ} (g : ‖z-Signal.main q‖ ≤ A^2/200)
    (v : |q| ≤ A/100) : ‖z-1‖ ≤ A^2/100 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Signal.main q) _).trans ?_
  rw [main_dist]
  have t : q^2 ≤ (A/100)^2 := by rw [← sq_abs];gcongr
  nlinarith only [g,t,sq_nonneg A]

#print axioms smaller

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
