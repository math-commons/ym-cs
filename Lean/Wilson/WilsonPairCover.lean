import WilsonJointInc
/-!
# Uniform clipped ratio on the gauge saturation of each prefix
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
    (sj : z ≠ j) (sq : z ≠ q) (t₀ : 0 < σ) {u I : ℕ} {θ : ℝ}
    (inside : u < (N z).val) (sep : u ≤ (y z-x z).valMinAbs.natAbs)
    (ready : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    (lrg : 2 ≤ l.val)
    (rp : I ≤ i → Room s δ w₁ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 i)
    (out : Available π₁ d 4 w₁)
    (price : Ceiling (4*a+4*a) s δ w₁ β₀ d σ I θ) (pos : 0 ≤ θ) (he : 1 ≤ β)

include diff p hj hq sj sq t₀ inside sep ready g po hb lrg rp out price pos he in
theorem cover_squares (live : 0 < i) :
    let C := Panel.single (squareLoop x j q a)
    let D := Panel.single (squareLoop y j q a)
    CoversRatio (C.combine D) π₁
      (Real.exp (lagLog θ (N z).val u - jointRate C π₁ D)) := by
  dsimp only
  apply covers_from_ratio _ π₁ (combine_valid _ _ (single_valid _) (single_valid _)) live
  intro v tv
  obtain ⟨y,b⟩ := every_square π₁ x y j q z a diff p hj hq sj sq t₀ inside sep
    ready g po hb lrg rp out price pos he live v tv
  refine ⟨y,?_⟩
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  rw [jointRatio,← joint_factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at b
  exact b

#print axioms cover_squares
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
