import WilsonPairShort
/-!
# The same integrable lag price at every positive prefix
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



variable {I P u : ℕ} {θ : ℝ}

def lagLog (θ : ℝ) (P u : ℕ) := θ + θ*Real.log (zoom P u)

lemma lag_exp (θ : ℝ) (x : u < P) :
    Real.exp (lagLog θ P u) = Real.exp θ * (zoom P u)^θ := by
  rw [lagLog,Real.exp_add,mul_comm θ,Real.rpow_def_of_pos (zero_lt_one.trans_le (zoom_one x))]

lemma lag_le (lo : 0 ≤ θ) (x : u < P) : θ ≤ lagLog θ P u :=
  le_add_of_nonneg_right (mul_nonneg lo (Real.log_nonneg (zoom_one x)))

theorem Ceiling.bound (y : Ceiling n s δ w₁ β₀ d σ I θ) (x : u < P)
    (g : 0 ≤ w₁) (dl : 0 < δ) (u₀ : 0 < β₀) (h : 1 ≤ β)
    {v : ℝ} (hv : v ≤ 1) :
    budgetAt n s δ w₁ β₀ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 v σ P u ≤
      Real.exp (lagLog θ P u) := by
  have z := y.lag u₀
  have a : exponent n s δ w₁ β₀ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 v +
      loss n s δ w₁ β₀ d * baselineLag σ ≤ θ :=
    (cold_rate g (by norm_num : (0:ℝ) ≤ 4) dl u₀ h hv _ _).trans z
  have f : power n s δ w₁ β₀ d ≤ θ := (cold_power u₀ _ _).trans z
  have k := mul_le_mul_of_nonneg_right f (Real.log_nonneg (zoom_one x))
  rw [budgetAt,Real.exp_le_exp,zone,lagLog]
  rw [power] at k
  linarith only [a,k]

#print axioms lag_exp
#print axioms lag_le
#print axioms Ceiling.bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
