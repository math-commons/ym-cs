import LoopMarkedCoverCharge
/-!
# Vanishing constant terms retain the radius after substitution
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

lemma monomial {A : Type} (x : A → ℂ) (hx : disk x)
    {η : ℝ} (p : ∀ j, ‖x j‖ ≤ η) (m : A →₀ ℕ) (y : m ≠ 0) :
    ‖(character x hx).atM m‖ ≤ η := by
  obtain ⟨j,h⟩ := Finsupp.support_nonempty_iff.mpr y
  have c : Finsupp.single j 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
  rw [← add_tsub_cancel_of_le c,Value.prod,Occurrence.point,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((character x hx).le _)).trans (p j)

lemma radial {A : Type} (F : Series A) (x : A → ℂ) (hx : disk x)
    {η : ℝ} (g : 0 ≤ η) (p : ∀ j, ‖x j‖ ≤ η) (h : ev 0 F = 0) :
    ‖ev x F‖ ≤ η*‖F‖ := by
  have z : entry 0 F = 0 := by
    rw [← read_zero _ (by intro; simp)]
    rwa [← rc_zero] at h
  refine (tsum_of_norm_bounded ((absolute F).1.hasSum.mul_left η) ?_).trans
    (mul_le_mul_of_nonneg_left (absolute F).2 g)
  intro m
  by_cases d : m = 0
  · simp [d,z]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (monomial x hx p m d) (norm_nonneg _)

#print axioms monomial
#print axioms radial
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

