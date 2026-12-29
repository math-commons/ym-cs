import LoopMarkedLagAlpha
/-!
# Common scalar coupon for zero and nonzero lags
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

variable {S j : ℕ}
    (s₁ : 0 < σ) (p : 2 ≤ l.val)
    (h : (l.val:ℝ)^i ≤ S)
    (x : j < S)

include s₁ h in
lemma lag_test (u : 0 < j) :
    fraction σ / zoom S j ≤ σ * j / (l.val:ℝ)^i := by
  have a : 1 ≤ (j:ℝ) := by exact_mod_cast u
  have k := mul_le_mul_of_nonneg_left a s₁.le
  have v := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) σ)
    (by positivity : 0 ≤ (j:ℝ)+1)
  have t : fraction σ / zoom S j = (fraction σ * (j+1))/S := by
    rw [zoom,div_div_eq_mul_div]
  rw [t]
  have g : 0 < (S:ℝ) := lt_of_lt_of_le (by positivity) h
  exact (div_le_div_of_nonneg_right (show fraction σ * (j+1) ≤ σ*j by
    unfold fraction; linarith only [k,v]) g.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h)

def Lag {o : ℕ} (D : Panel.Family N o) (l : ℕ+) (i : ℕ) (σ : ℝ) (j : ℕ) :=
  ∀ α, 0 < α → α ≤ σ*j/(l.val:ℝ)^i → Across C D l i σ α

variable {o : ℕ} (D : Panel.Family N o) (sep : Lag C D l i σ j)

include sep s₁ x h in
lemma Lag.across (u : 0 < j) : Across C D l i σ (fraction σ/zoom S j) :=
  sep _ (div_pos (fraction_pos s₁) (zero_lt_one.trans_le (zoom_one x))) (lag_test s₁ h u)

#print axioms lag_test
#print axioms Lag.across
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

