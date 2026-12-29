import LoopMarkedCoverDescend
/-!
# From a single arc reach condition to spread on every retained step
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable (w : ∀ j k : Fin n, Choice C.rule j k) {μ κ α a : ℝ}
    (p : 2 ≤ l.val) (v : 0 < μ)
    {J' : Field (fine l M) → ℂ} {U' : (Field N → ℂ) → Field (fine l M) → ℂ}
    (old : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β J' U')

def Reach (σ μ κ : ℝ) :=
  0 ≤ κ ∧ ∀ i j x, x ∈ (w i j).hull →
    μ*gap (C.origin x) (C.origin i) ≤ κ + σ*gap (C.origin i) (C.origin j)

def offset (κ μ σ : ℝ) := κ + 6*(μ+σ)

include p v in
theorem Reach.spread (h : Reach C w σ μ κ) :
    Spread C.rule w (Panel.sites C old) σ μ (offset κ μ σ) := by
  intro j k x hx
  have a := mul_le_mul_of_nonneg_left (abs_le.mp (prefix_gap C old p x j)).2 v.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp (prefix_gap C old p j k)).1 hσ
  have y := div_le_div_of_nonneg_right (h.2 j k x hx) (pow_nonneg
    (Nat.cast_nonneg (α:=ℝ) l.val) (i+1))
  have t := div_le_self h.1 (large_power l (i+1))
  rw [add_div,mul_div_assoc,mul_div_assoc] at y
  unfold offset
  linarith only [a,b,y,t]

#print axioms Reach
#print axioms Reach.spread
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

