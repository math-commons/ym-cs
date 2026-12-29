import LoopMarkedLetters

/-!
# Distributed price from the incident sums of anchored Taylor series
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
def joint (x : Site (fine l M)) :=
  RowSubstitution.w (TwoFields.mark p)
    (mul_nonneg (mul_nonneg zero_le_two hσ)
      (by positivity : (0:ℝ) ≤ 1/(l.val:ℝ))) {locate x}

def kernel (σ : ℝ) (x : Free l M) (a : Site (fine l M)) :=
  Real.exp (-(σ * dist (Slice.anchor l M x) (scaledSite l a)))

def incident (x : Free l M) :=
  ∑ i, kernel σ x (q i) * cost (joint p hσ (q i)) (A i)


lemma joint_eq (a : Letter l M J n) :
    (joint p hσ (q a.1)).val a.2.val = Real.exp (2*σ*width p q a) := by
  unfold joint width BoundMarks.extent RowSubstitution.w
  simp only [BoundMarks.positions]
  congr 1
  ring

lemma width_lower (x : Free l M) (a : Letter l M J n)
    (h : x ∈ (letter s p A q σ).S a) :
    dist (Slice.anchor l M x) (scaledSite l (q a.1)) ≤ width p q a := by
  have w := BoundMarks.fits p q a _ (BoundMarks.keeps_high s p A q a x h) _
    (BoundMarks.base p q a)
  unfold width
  linarith

lemma local_price (r : P.r = highRadius s) (x : Free l M) (a : Letter l M J n)
    (h : x ∈ (letter s p A q σ).S a) :
    Real.exp (8*((letter s p A q σ).S a).card) * (letter s p A q σ).charge P a ≤
      kernel σ x (q a.1) * ((joint p hσ (q a.1)).val a.2.val * ‖entry a.2.val (A a.1)‖) := by
  have z := charged s P p A q σ r a
  rw [mul_add,mul_one,add_comm,Real.exp_add,mul_assoc] at z
  have t := le_of_mul_le_mul_left z (Real.exp_pos 8)
  refine t.trans ?_
  rw [joint_eq p q hσ a,kernel,← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left (width_lower s p A q x a h) hσ])

lemma local_sum (T : Finset (Live l M J)) (i : Fin n) :
    ∑ a ∈ T, (joint p hσ (q i)).val a.val * ‖entry a.val (A i)‖ ≤
      cost (joint p hσ (q i)) (A i) := by
  have h := (converges (joint p hσ (q i)) (A i)).sum_le_tsum (T.image Subtype.val)
    (fun _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))
  rwa [sum_image Subtype.val_injective.injOn] at h

theorem distributed_of_incident [LinearOrder (Free l M)] (r : P.r = highRadius s)
    (a : ∀ x, incident p A q hσ x ≤ 1/2) :
    Distributed (letter s p A q σ) P := by
  letI : DecidableEq (Free l M) := LinearOrder.toDecidableEq
  intro F x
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

theorem target_of_cost (r : P.r = highRadius s)
    (a : Real.exp 8 * (∑ i, cost (joint p hσ (q i)) (A i)) ≤ 1/2) :
    Target (letter s p A q σ) P := by
  intro F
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

#print axioms target_of_cost
#print axioms joint_eq
#print axioms width_lower
#print axioms local_price
#print axioms local_sum
#print axioms distributed_of_incident
end YMCS.Torus.WilsonLoop.Marked
