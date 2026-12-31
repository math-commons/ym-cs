import ParityMovingPart
/-!
# Degree and tail bounds on actual angular displacements
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Degrees
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type} (F : Series J) (v : J → ℝ)
variable [Fintype J]

lemma normalize_box : ∃ u : J → ℝ, (∀ i, |u i| ≤ 1) ∧ ‖v‖ • u = v := by
  by_cases h : v = 0
  · exact ⟨0,by simp,by simp [h]⟩
  have n := (norm_pos_iff.mpr h).ne'
  refine ⟨‖v‖⁻¹ • v,?_,smul_inv_smul₀ n v⟩
  intro i
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ n]

theorem part_bound (d : ℕ) :
    ‖evaluateReal (degreePart d F) v‖ ≤ ‖v‖^d * ‖degreePart d F‖ := by
  obtain ⟨u,h,e⟩ := normalize_box v
  have z := at_degree F u d ‖v‖
  rw [e] at z
  rw [z,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm,eval_eq _ _ h]
  exact mul_le_mul_of_nonneg_left (contract _ _) (by positivity)

theorem from_bound (d : ℕ) (h : ‖v‖ ≤ 1) :
    ‖evaluateReal (fromDegree d F) v‖ ≤ ‖v‖^d * ‖F‖ := by
  obtain ⟨u,b,e⟩ := normalize_box v
  have z := ray_bound u b F d (show |‖v‖| ≤ 1 by rwa [abs_norm])
  rwa [ray_unrestricted,e,abs_norm] at z

theorem quadratic_split (h : degreePart 1 F = 0) (b : ‖v‖ ≤ 1) :
    evaluateReal F v - evaluateReal F 0 =
      evaluateReal (degreePart 2 F) v + evaluateReal (fromDegree 3 F) v := by
  obtain ⟨u,a,e⟩ := normalize_box v
  have z := polynomial u a F (show |‖v‖| ≤ 1 by rwa [abs_norm])
  have q : ray u 0 1 = 0 := by rw [unit u a,map_zero]
  rw [h,q,mul_zero,add_zero,← part_ray,ray_unrestricted,ray_unrestricted,ray_unrestricted,
    ray_unrestricted,e,zero_smul] at z
  rw [z]
  ring

#print axioms part_bound
#print axioms from_bound
#print axioms quadratic_split
end YMCS.Degrees
end
