import WilsonPeriod
/-!
# Expectation normalization cancels two unrelated real counterterms exactly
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


def shapeMean (β : ℝ) (k : ℤ) (C : Contour N) : ℂ := Torus.expectation β k C.value

def relative (β : ℝ) (k : ℤ) (C D : Contour N) : ℂ :=
    Torus.expectation β k (fun V => C.value V * D.value V) /
    (shapeMean β k C * shapeMean β k D)

lemma ratio_rescale (x y a b z : ℂ) (u : x ≠ 0) (v : y ≠ 0) :
    z / (a*b) = (x*y*z) / ((x*a)*(y*b)) := by
  rw [show x*a*(y*b) = x*y*(a*b) by ring, mul_div_mul_left _ _ (mul_ne_zero u v)]

def CommonHistory.ratio :=
  relative (m.record.z 0).coupling k (squareLoop x j q a)
    (squareLoop (lagSite x z rev u) j q a)

theorem CommonHistory.cancel :
    m.ratio x j q a z rev u = m.pair x j q a z rev u /
      (m.tilted x j q a * m.tilted (lagSite x z rev u) j q a) := by
  unfold ratio relative shapeMean pair tilted
  dsimp only
  exact ratio_rescale _ _ _ _ _ (by simp) (by simp)

lemma half_lower {X : ℂ} (h : ‖X-1‖ ≤ 1/2) : 1/2 ≤ ‖X‖ := by
  have z := norm_le_norm_sub_add 1 X
  rw [norm_one,norm_sub_rev] at z
  linarith

lemma both_lower {X Y Z : ℂ} (v : 1/2 ≤ ‖X‖) (w : 1/2 ≤ ‖Y‖) :
    ‖Z / (X*Y)‖ ≤ 4*‖Z‖ := by
  have e := mul_le_mul v w (by norm_num) (norm_nonneg _)
  have p : 0 < ‖X‖*‖Y‖ := by linarith only [e]
  rw [norm_div,norm_mul,div_le_iff₀ p]
  exact (le_mul_of_one_le_right (norm_nonneg _) (show 1 ≤ 4*(‖X‖*‖Y‖) by
    linarith only [e])).trans_eq (by ring)

#print axioms shapeMean
#print axioms relative
#print axioms CommonHistory.cancel
#print axioms half_lower
#print axioms both_lower
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
