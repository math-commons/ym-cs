import LoopMarkedScale

/-!
# Paying the full local source allowance using the repriced radius
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost
open Slice.BoundMarks (Live Letter)
variable {n : ℕ} {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (P : Parameters)
    (p : J → Point (fine l M) 1)
    (A : Fin n → AbsoluteSeries.A (TwoFields.Key l M J))
    (q : Fin n → Site (fine l M))

variable {σ : ℝ} (hσ : 0 ≤ σ)

variable {D : ℝ} (h : 1 ≤ D) (k : D ≤ P.C)
theorem distributed_shrink [LinearOrder (Free l M)] (r : P.r = highRadius s)
    (a : ∀ x, incident p A q hσ x ≤ D/2) :
    Distributed (letter s p A q σ) (shrink P h k) := by
  letI : DecidableEq (Free l M) := LinearOrder.toDecidableEq
  intro F x
  refine (shrink_price P h k (letter s p A q σ) _
    (fun i => Real.exp (8*((letter s p A q σ).S i).card)) (fun _ => (Real.exp_pos _).le)).trans ?_
  rw [div_le_iff₀ (zero_lt_one.trans_le h),show 1/2 * D = D/2 by ring]
  let T := F.image Prod.snd
  have sub : F ⊆ univ ×ˢ T := fun y hy =>
    mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hy⟩
  refine (sum_le_sum fun j hj => local_price s P p A q hσ r x j (mem_filter.mp hj).2).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg ((filter_subset _ F).trans sub) ?_).trans ?_
  · exact fun _ _ _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))
  rw [sum_product]
  refine le_trans (sum_le_sum fun i _ => ?_) (a x)
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (local_sum p A q hσ T i) (Real.exp_pos _).le

theorem target_shrink (r : P.r = highRadius s)
    (a : Real.exp 8 * (∑ i, cost (joint p hσ (q i)) (A i)) ≤ D/2) :
    Target (letter s p A q σ) (shrink P h k) := by
  intro F
  refine (shrink_price P h k (letter s p A q σ) _
    (fun i => Real.exp (8*(((letter s p A q σ).S i).card+1:ℝ))) (fun _ => (Real.exp_pos _).le)).trans ?_
  rw [div_le_iff₀ (zero_lt_one.trans_le h),show 1/2 * D = D/2 by ring]
  let T := F.image Prod.snd
  have sub : F ⊆ univ ×ˢ T := fun y hy =>
    mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hy⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
    mul_nonneg (Real.exp_pos _).le ((letter s p A q σ).charge_nn P i))).trans ?_
  refine (sum_le_sum fun i _ => (charged s P p A q σ r i).trans
    (show _ ≤ Real.exp 8 * ((joint p hσ (q i.1)).val i.2.val * ‖entry i.2.val (A i.1)‖)
      from ?_)).trans ?_
  · rw [joint_eq p q hσ i]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg (BoundMarks.extent_nonneg p q i) (by norm_num))
  rw [← mul_sum,sum_product]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => local_sum p A q hσ T i)
    (Real.exp_pos _).le).trans a


#print axioms distributed_shrink
#print axioms target_shrink
end YMCS.Torus.WilsonLoop.Marked
