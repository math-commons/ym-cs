import LoopMarkedQuietFinal
/-!
# A quadratic interaction bound for signed readings at the identity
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

variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    (h : Panel.path C e w₁ π₁ V T K₁ X)
variable {R : Fin i → MatrixAt n} (y : Exact C π₁ e w₁ X R)
    (u : 0 < i) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (small : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (f : Panel.history C π₁ e w₁ V T K₁ X)
variable {T₀ H₀ : ℝ} (n₀ : 0 ≤ T₀) (h₀ : 0 ≤ H₀)
    (u₀ : Orthogonal C.rule w e R)
    (cap : 2*(coefficient d*T₀) ≤ Real.log d.val)
    (rows : ∀ x, timeHalo C.rule R w x ≤ T₀)
    (r₀ : crossSum C.rule R w ≤ H₀)
    (lrg : 0 ≤ rowFee s δ β₀ w₁)

include f y u hb small lrg cap rows r₀ n₀ h₀ u₀ in
theorem blank_signed (po : 0 < b) :
    ‖(Real.exp (PairSum.rate C.rule R w) : ℂ) * rawRatio C π₁ 0 - C.rule.fn 1‖ ≤
      priceError (balancedPrice n d (rowFee s δ β₀ w₁) T₀) (coefficient d*H₀)
        (coefficient d*T₀) (r*totalBill s δ β₀ w₁ β) := by
  have price : Price e 1 C.rule R w :=
    ⟨y.small C π₁ e small,fun x => (blank_toll e C.rule R w x rows).trans cap⟩
  have a := f.formula C π₁ e w₁ u hb
  have z : ‖(0 : AngleSlot M → ℝ)‖ ≤ b := by simpa using po.le
  have t' := (angular_gain T (f.2.2.1.account.mixed ()).1 0 (z.trans hb)).trans
    (mul_le_mul_of_nonneg_right a.2.1 (norm_nonneg _))
  rw [norm_zero,mul_zero] at t'
  rw [rawRatio,(a.2.2 0 z).2,common_zero,mul_assoc,← NormedSpace.exp_add]
  refine blank_estimate e C.rule R w lrg (y.rows C π₁ e) rows r₀ n₀ h₀ price u₀ y.2 ?_
  exact (norm_add_le _ _).trans ((add_le_add a.1 t').trans (add_zero _).le)

#print axioms blank_signed
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

