import LoopMarkedExitEarly
/-!
# No depth threshold for corrected amplitude control with linear exposure to the first layers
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

include y in
lemma Exact.fullCharge (pos : 0 < δ) :
    selfRate C π₁ ≤ i * feePerLayer s δ β₀ w₁ n := by
  have h (x : Fin i) : (∑ j, ∑ k, R x j k) ≤ n * rowFee s δ β₀ w₁ := by
    simpa using sum_le_sum (s:=univ) (fun j _ =>
      (sum_le_sum (s:=univ) (fun k _ => le_abs_self (R x j k))).trans ((y.rows C π₁ e x).2 j))
  rw [self_eq C _ (P:=R) ⟨w₁,y.1⟩ pos,fullRate,feePerLayer,mul_left_comm (i:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (by simpa using sum_le_sum (s:=univ) (fun x _ => h x)) (by norm_num)

include f y z u hb in
theorem early_ratio :
    ‖rawRatio C π₁ v‖ ≤ Real.exp
      (i*(2*(n*(coefficient d * rowFee s δ β₀ w₁))) +
       (r * totalBill s δ β₀ w₁ β + r * fixed s δ β₀ w₁)) := by
  have a := f.formula C π₁ e w₁ u hb
  have k := (freeze_bound _ (rc_unit (unit_box (z.trans hb))) T).trans a.2.1
  have h : ‖Ink.assemble X‖ ≤ i*(2*(n*(coefficient d * rowFee s δ β₀ w₁))) := by
    rw [y.2]
    exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s:=univ) (fun j _ => early_polynomial e (R j) (y.rows C π₁ e j).2))
  rw [rawRatio,(a.2.2 v z).2,mul_assoc,← NormedSpace.exp_add,← NormedSpace.exp_add,ruleAt]
  refine (Panel.decode_bound _ _ _ _ _ (factor_bound d) (Ink.unit_entries V _)).trans ?_
  exact (Ink.exp_norm _).trans (Real.exp_le_exp.mpr
    ((norm_add_le _ _).trans (add_le_add h ((norm_add_le _ _).trans (add_le_add a.1 k)))))

#print axioms Exact.fullCharge
#print axioms early_ratio
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

