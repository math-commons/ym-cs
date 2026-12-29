import WilsonStation
/-!
# Bounding the noise on a small ball, independently of the history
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



variable {I : ℕ} {θ : ℝ}
lemma Ceiling.noise_le (u : Ceiling n s δ w₁ β₀ d σ I θ) (f : 0 < β₀) (h : 1 ≤ β)
    {v : ℝ} (p : 0 ≤ v) (g : v ≤ 1) :
    noise n s δ w₁ β₀ β d (σ/2) (2*σ) 4 σ v ≤ Real.exp θ - 1 := by
  rw [noise]
  refine sub_le_sub (Real.exp_le_exp.mpr (le_trans ?_ (u.lag f))) le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [accuracy,squareFee,coldFee]
  refine le_trans (add_le_add ?_ ?_) ((le_add_of_nonneg_right
    (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) p).trans
      (mul_le_of_le_one_left (abs_nonneg _) g)
  exact (div_le_div_of_nonneg_right (le_abs_self _) (zero_le_one.trans h)).trans
    (div_le_self (abs_nonneg _) h)

def variation (n : ℕ) (l : ℕ+) (w₁ : ℝ) (i : ℕ) (b : ℝ) :=
  (n * (4 * (b * reduced l w₁ (i-1))))^2 / 2

lemma variation_nonneg (n : ℕ) (l : ℕ+) (w₁ : ℝ) (i : ℕ) (b : ℝ) :
    0 ≤ variation n l w₁ i b := by unfold variation; positivity

lemma variation_mono {a : ℝ} (x : 0 ≤ w₁) (p : 0 ≤ a) (q : a ≤ b) :
    variation n l w₁ i a ≤ variation n l w₁ i b := by
  unfold variation reduced
  gcongr

#print axioms Ceiling.noise_le
#print axioms variation_nonneg
#print axioms variation_mono
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
