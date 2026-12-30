import WSignalCapture
/-!
# Cauchy bound for a trial against the same Gram series that appears in the signed integral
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open PairSum (MatrixAt Chain)
variable (w : Fin n → ℝ) (f : Fields N →ₗ[ℝ] ℝ) (A : List (MatrixAt n))


lemma trial_of_match
    (ht : 0 < τ) (hb : 0 ≤ b)
    (ker : ∀ x y, Same (q l τ 0 N β₀) x y → f x = f y)
    (h : Captures C w f π₁) (g : Chain C w₁ π₁ A) :
    Trial π₁ f (charge w A) := by
  intro x y hx
  induction π₁ generalizing A with
  | start =>
    change y = x at hx
    rw [show A = [] from g,hx]
    change (f x - f x)^2 ≤ _ * 0
    simp
  | @next i M β ε A₀ G B E J U W past he sq p mv rd ih =>
    obtain ⟨v,Z₀,u,z,a,e⟩ := hx
    obtain ⟨V,D,L,A,rfl,Veq,fits,_,t⟩ := g
    obtain rfl := PairSum.whitening Z₀ D
    obtain ⟨hp,d⟩ := h
    have read := ker _ _ (inherits past ht hb a)
    rw [map_add,map_add,d V _ L Veq fits] at read
    rw [charge_cons,show q l τ 0 N β₀ x x - q l τ (i+1) M (β/l.val) y y =
      (q l τ 0 N β₀ x x - q l τ i (fine l M) β v v) + ‖u‖^2 by rw [e];ring]
    refine patch_bound (b:=⟪u,combineRows L w⟫) (savings past z) (sq_nonneg _) (charge_positive C past w A t)
      (sq_nonneg _) (ih A hp t v z) ?_ ?_
    · exact (sq_le_sq.mpr (abs_real_inner_le_norm u (combineRows L w) |>.trans
        (le_abs_self _))).trans_eq (mul_pow _ _ _)
    change f x - f (ladder past (lowLift B y)) = _
    rw [real_inner_comm (combineRows L w) u]
    linarith only [read]

#print axioms trial_of_match
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
