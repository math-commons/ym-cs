import ParityRootJet
/-!
# Only the localized direction needs a spatial weight
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Degrees YMCS.SeriesGradient
namespace RootJet
open YMCS.SpatialCost
variable {J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Series J)
    (L : J → E →L[ℝ] ℝ)
variable (w : Weight (J →₀ ℕ)) {x y : E} {a b : ℝ}
  (ha : 0 ≤ a) (hb : 0 ≤ b)
  (u : ∀ i, |L i x| ≤ a)
  (v : ∀ (m : J →₀ ℕ) (i : J), i ∈ m.support → |L i y| ≤ b * w.val m)

include ha hb u v in
lemma mono_bound (m : J →₀ ℕ) :
    |crossTerm (mono F L m) x y| ≤ (w.val m * ‖entry m F‖) * (2*a*b) := by
  by_cases e : deg m = 2
  · obtain ⟨i,j,n,h⟩ := card_eq_two.mp e
    have hi : i ∈ slots m := by rw [h];simp
    have hj : j ∈ slots m := by rw [h];simp
    have t := v m i.1 (mem_sigma.mp hi).1
    have r := v m j.1 (mem_sigma.mp hj).1
    have d : crossTerm (mono F L m) x y =
        (entry m F).im * (L i.1 x * L j.1 y + L j.1 x * L i.1 y) := by
      simp only [crossTerm,mono_eq F L m n h,map_add,map_zero,degreePart,select_entry,if_pos e]
      ring
    rw [d,abs_mul]
    have c := (abs_add_le (L i.1 x * L j.1 y) (L j.1 x * L i.1 y))
    rw [abs_mul,abs_mul] at c
    refine (mul_le_mul (Complex.abs_im_le_norm _) (c.trans (add_le_add
      (mul_le_mul (u _) r (abs_nonneg _) ha)
      (mul_le_mul (u _) t (abs_nonneg _) ha)))
      (abs_nonneg _) (norm_nonneg _)).trans_eq ?_
    ring
  simp only [crossTerm,mono,SeriesGradient.term,degreePart,select_entry,if_neg e,zero_mul,
    Complex.zero_im,sub_zero,abs_zero]
  exact mul_nonneg (mul_nonneg (pos w _) (norm_nonneg _))
    (by positivity)

variable [Fintype J]

include ha hb u v in
theorem mixed :
    |crossTerm (form F L) x y| ≤ cost w F * (2*a*b) := by
  have c := (converges w F).sum_le_tsum (Ward.Scalar.pool J 2)
    (fun m _ => mul_nonneg (pos w _) (norm_nonneg _))
  rw [crossTerm,read,read,read,read,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun m _ => mono_bound F L w ha hb u v m)).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right c (by positivity)

#print axioms mono_bound
#print axioms mixed
end RootJet
end YMCS.Curvature.Block.Matching
end
