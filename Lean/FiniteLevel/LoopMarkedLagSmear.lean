import LoopMarkedLagCeiling
/-!
# Haar-integrated retained physical square correlations at every lag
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

def tubeSquare (Z₀ : ℝ) (u : ℕ) :=
  let c := Panel.single (squareLoop x j q a)
  let f := Panel.single (squareLoop (lagSite x z rev u) j q a)
  rescaled (c.combine f) π₁
    ((Real.exp (selfRate c π₁) : ℂ) * (Real.exp (selfRate f π₁) : ℂ)) Z₀

include diff p hj hq sj sq t₀ ready g po hb lrg rp out pos paid in
theorem tube_control {u : ℕ} (h : 2*u ≤ (N z).val) :
    ‖tubeSquare π₁ x j q z a rev Z₀ u‖ ≤
      4 * budgetAt (4*a+4*a) s δ w₁ β₀ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 b σ (N z).val u := by
  have r : u < (N z).val := by have k := (N z).pos; omega
  have h₀ : 0 < β₀ := by
    have b' := lt_of_lt_of_le zero_lt_one rp.time
    rw [← π₁.scales]
    positivity
  refine integrated _ π₁ _ pos (Real.exp_pos _).le
    (combine_valid _ _ (single_valid _) (single_valid _)) paid ?_
  intro v tv
  have t₀' := square_lag π₁ x (lagSite x z rev u) j q z a diff p hj hq sj sq t₀
    (large_side π₁ z) r (lagSite_dist x z rev u h).ge ready g po hb lrg rp out v tv
  exact ⟨t₀'.1,t₀'.2.trans (budget_mono _ _ _ g ready.cut (by norm_num) h₀ tv)⟩

#print axioms tubeSquare
#print axioms tube_control
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

