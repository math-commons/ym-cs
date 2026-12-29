import LoopMarkedLagCoupon
/-!
# Signed Gram leakage bounded by a contact-depth count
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

variable (w : ∀ j k : Fin n, Choice C.rule j k)
    {μ κ a₀ : ℝ} {ub : Fin n → Axis}
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (y₀ : 0 ≤ rowFee s δ β₀ w₁)
variable {Y : List (MatrixAt n)}
    (geo : Geometry C w μ κ π₁ a₀)
    (built : Chain C w₁ π₁ Y)

include geo built y₀ in
theorem Chain.coupon :
    leakage C.rule w Y ≤ n*PairSum.coupon a₀*rowFee s δ β₀ w₁ := by
  induction π₁ generalizing Y a₀ with
  | start =>
    rw [show Y = [] from built,leakage]
    have n₀ := coupon_nn a₀
    positivity
  | @next j M β ε A G B E J U W past he sq y move read ih =>
    obtain ⟨_,_,L,D,h,_,_,q,x₁⟩ := built
    have c : Far C.rule w (Panel.sites C past) σ (max a₀ 0) := by
      intro x z h
      exact max_le (geo.2.2 x z h) (mul_nonneg hσ dist_nonneg)
    have g := far_cost _ _ _ _ q c
    have k := mul_le_mul_of_nonneg_right (coupon_step a₀)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) y₀)
    have y := ih geo.1 x₁
    rw [h,leakage]
    linarith only [g,k,y]

include mu lrg in
theorem at_contact {a : ℝ} (h : Reach C w σ μ κ) (z : a+i ≤ 0) :
    Geometry C w μ (offset κ μ σ) π₁ a := by
  induction π₁ generalizing a with
  | start => trivial
  | @next j M β ε A G B E J U W past he sq y move read ih =>
    rw [Nat.cast_succ] at z
    refine ⟨ih (by linarith),h.spread C w lrg mu past,?_⟩
    intro x y t
    exact le_trans (by linarith [(Nat.cast_nonneg (α:=ℝ) j)] : a ≤ 0)
      (mul_nonneg hσ dist_nonneg)

#print axioms Chain.coupon
#print axioms at_contact
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

