import LoopMarkedLagSmear
/-!
# Short physical time windows after the signed terminal integral and the bare normalization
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

variable (x y : Site N) (j q z : Axis) (a : ℕ)
    (diff : j ≠ q) (p : 0 < a) (hj : 2*a ≤ (N j).val) (hq : 2*a ≤ (N q).val)
    (sj : z ≠ j) (sq : z ≠ q) (t₀ : 0 < σ)
    (ready : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    (lrg : 2 ≤ l.val) (rp : Room s δ w₁ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 i)
    (out : Available π₁ d 4 w₁)


variable (rev : Bool) (v : AngleSlot M → ℝ) (tv : ‖v‖ ≤ b)
    {m₁ : ℕ} (half : 2*(m₁-1) ≤ (N z).val)
variable {Z₀ : ℝ} (pos : 0 < Z₀) (paid : (∫ Y, ‖J Y‖ ∂prior M) / Z₀ ≤ 4)

include diff p hj hq sj sq t₀ ready g po hb lrg rp out pos paid half in
theorem tube_window {θ : ℝ} (lo : 0 ≤ θ) (hi : θ < 1)
    (small : power (4*a+4*a) s δ w₁ β₀ d ≤ θ) :
    (∑ u ∈ range m₁, ‖tubeSquare π₁ x j q z a rev Z₀ u‖) / (N z).val ≤
      4 * strength (4*a+4*a) s δ w₁ β₀ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 b σ * tailMass θ (N z).val m₁ := by
  have r := (N z).pos
  have y (u : ℕ) (h : u ∈ range m₁) :
      ‖tubeSquare π₁ x j q z a rev Z₀ u‖ ≤
        4 * strength (4*a+4*a) s δ w₁ β₀ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 b σ * (zoom (N z).val u)^θ := by
    have hz := mem_range.mp h
    have l := tube_control π₁ x j q z a diff p hj hq sj sq t₀ ready g po hb lrg rp out
      rev pos paid (show 2*u ≤ (N z).val by omega)
    have i : u < (N z).val := by omega
    rw [exact_budget _ _ _ _ _ _ _ _ _ _ _ _ i,← mul_assoc] at l
    exact l.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (zoom_one i) small)
      (mul_nonneg (by norm_num) (Real.exp_pos _).le))
  refine (div_le_div_of_nonneg_right (sum_le_sum y) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (strip_average lo hi r m₁)
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)

#print axioms tube_window
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

