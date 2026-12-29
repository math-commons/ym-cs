import LoopMarkedCoverRate
/-!
# A physical polynomial lower bound for the unscaled retained ratio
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

variable {μ κ a₀ η : ℝ} {ub : Fin n → Axis}
    (a : Ready s δ β) (g : 0 ≤ w₁)
    (po : 0 < b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (geo : Geometry C w μ κ π₁ a₀) (rp : Room s δ w₁ β d μ κ B₀ i)
    (out : Panel.Output C π₁ e w₁)
    (p : Control C π₁ e w w₁ a₀) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b)
    (id₁ : C.rule.fn 1 = 1)

lemma unscale (z : ℂ) (r q a : ℝ)
    (h : ‖(Real.exp r : ℂ) * z - 1‖ ≤ Real.exp q - 1)
    (b : r ≤ a) :
    (2 - Real.exp q)*Real.exp (-a) ≤ ‖z‖ := by
  have t := norm_sub_norm_le (1:ℂ) ((Real.exp r : ℂ) * z)
  rw [norm_sub_rev,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at t
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  rw [mul_comm]
  exact le_trans (by linarith only [t,h] : 2 - Real.exp q ≤ Real.exp r * ‖z‖)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr b) (norm_nonneg _))

include p z id₁ in
theorem Control.floor :
    (2 - Real.exp (ceiling n i d s δ w₁ β₀ a₀ ‖v‖)) *
    Real.exp (-(3/2 * (i * (n * rowFee s δ β₀ w₁)))) ≤
    ‖U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v)‖ := by
  obtain ⟨_,_,_,_,_,_,y,f⟩ := p
  have c := (f v z).2
  rw [id₁] at c
  exact unscale _ _ _ _ c ((le_abs_self _).trans (rate_bound C π₁ e y w))

#print axioms unscale
#print axioms Control.floor
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

