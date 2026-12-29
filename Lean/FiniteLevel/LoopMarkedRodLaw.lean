import LoopMarkedRodResolve
/-!
# Normalized bounds on the actual terminal ratio under a finite packet resolution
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


namespace Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)
open NormedSpace
variable {V : Fin n → Chart M t b} {T : Series (Var M r)} {P : Series (Fin r)}
    {X : Fin r → Series (Fin r)} (w₁ : ℝ)
    (h : Formula (s:=s) (δ:=δ) (β₀:=β₀) (β:=β) (k:=k) (J:=J) (U:=U) C e w₁ V T X P)
    {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (small : b ≤ 1)
    {ι : Type} {A : ι → Rod.Piece (labels e)} {W : Finset ι}
    {level : ι → ℕ} {debt : ι → ℝ}
    (cl : Rod.Resolution C.rule e (Ink.observed V (expPoint t v)) (Ink.assemble X)
      A W level debt)

include h hv small cl in
theorem Formula.normalized :
    ‖Rod.discount A W *
      (U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v))‖ ≤
      Real.exp ((∑ i ∈ W, debt i) + r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁) := by
  have u := (freeze_bound _ (rc_unit (unit_box (hv.trans small))) T).trans h.2.1
  rw [(h.2.2 _ hv).2,mul_assoc,add_assoc,Real.exp_add]
  refine (cl.norm _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← NormedSpace.exp_add]
  exact (Ink.exp_norm _).trans (Real.exp_le_exp.mpr
    ((norm_add_le _ _).trans (add_le_add h.1 u)))

include h hv small cl in
theorem Formula.normalized_error :
    ‖Rod.discount A W *
      (U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v) -
       ruleAt e C.rule (Ink.observed V (expPoint t v))
         (exp (Ink.assemble X) * exp (frozen (rc v) T)))‖ ≤
      Real.exp (∑ i ∈ W, debt i) * ((Real.exp (r*totalBill s δ β₀ w₁ β)-1) *
        Real.exp (r*fixed s δ β₀ w₁)) := by
  have u := (freeze_bound _ (rc_unit (unit_box (hv.trans small))) T).trans h.2.1
  rw [(h.2.2 _ hv).2,← map_sub,show exp (Ink.assemble X) * exp P * exp (frozen (rc v) T) -
    exp (Ink.assemble X) * exp (frozen (rc v) T) =
    exp (Ink.assemble X) * ((exp P - 1)*exp (frozen (rc v) T)) by ring]
  exact (cl.norm _).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul ((Ink.exp_rest _).trans (sub_le_sub (Real.exp_le_exp.mpr h.1) le_rfl))
        ((Ink.exp_norm _).trans (Real.exp_le_exp.mpr u)) (norm_nonneg _)
        (sub_nonneg.mpr (Real.one_le_exp ((norm_nonneg _).trans h.1))))) (Real.exp_pos _).le)

#print axioms Formula.normalized
#print axioms Formula.normalized_error
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

