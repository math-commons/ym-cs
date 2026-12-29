import LoopMarkedColdBill
/-!
# The universal oriented square window bound at fixed sufficiently large terminal coupling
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
variable {θ : ℝ} (lo : 0 ≤ θ) (hi : θ < 1)
    (ok : 4*(M j).val*squareFee s δ w₁ d σ ≤ θ*β)

include diff p hj hq sj sq t₀ ready g po hb lrg rp out pos paid half lo hi ok in
theorem short_window :
    (∑ u ∈ range m₁, ‖tubeSquare π₁ x j q z a rev Z₀ u‖) / (N z).val ≤
      4 * Real.exp θ * tailMass θ (N z).val m₁ := by
  have p₀ := zero_lt_one.trans_le rp.time
  have u₀ : 0 < β₀ := by rw [← π₁.scales]; positivity
  have q₀ := threshold π₁ d j hj p₀ ok
  have cheap : power (4*a+4*a) s δ w₁ β₀ d ≤ θ :=
    (cold_power u₀ _ _).trans q₀
  have bill : strength (4*a+4*a) s δ w₁ β₀ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 b σ ≤ Real.exp θ :=
    Real.exp_le_exp.mpr ((cold_rate g (by norm_num : (0:ℝ) ≤ 4) ready.cut u₀ rp.time hb _ _).trans q₀)
  have b' := tube_window π₁ x j q z a diff p hj hq sj sq t₀ ready g po hb lrg rp out
    rev half pos paid lo hi cheap
  exact b'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bill (by norm_num))
    (by unfold tailMass; have hr := (N z).pos; have s := sub_pos.mpr hi; positivity))

#print axioms short_window
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

