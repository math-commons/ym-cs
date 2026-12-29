import LoopTimeSlabReduce
/-!
# Reflection is the adjoint of a smeared insertion
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

variable [CompleteSpace E] (B : E →L[ℂ] E) (d : ℝ≥0) {v w : ℝ → ℂ}
open ContinuousLinearMap (adjoint)

lemma reflect_integral (f : ℝ → ℂ) :
    ∫ t in Set.Ioo 0 (d:ℝ), f ((d:ℝ)-t) = ∫ t in Set.Ioo 0 (d:ℝ), f t := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=(d:ℝ)) f (d:ℝ)
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le (NNReal.coe_nonneg d),
    intervalIntegral.integral_of_le (NNReal.coe_nonneg d),integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at h
  exact h

lemma place_reflection (x y : E) (t : ℝ) :
    ⟪place A B d ((d:ℝ)-t) x,y⟫_ℂ = ⟪x,place A (adjoint B) d t y⟫_ℂ := by
  rw [place_apply,place_apply,sub_sub_cancel,A.symm,← A.symm _ x,ContinuousLinearMap.adjoint_inner_right]

theorem slab_adjoint (h : IntegrableOn w (Set.Ioo 0 (d:ℝ)))
    (k : IntegrableOn v (Set.Ioo 0 (d:ℝ))) (e : ∀ t ∈ Set.Ioo 0 (d:ℝ), conj (w ((d:ℝ)-t)) = v t) :
    adjoint (slab A B d w) = slab A (adjoint B) d v := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,slab_inner _ _ _ h,
    ← integral_conj,slab_inner _ _ _ k]
  rw [← reflect_integral d]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t p
  simp only [map_mul,e t p,inner_conj_symm,place_reflection]

theorem slab_symmetric (b : IsSelfAdjoint B) (h : IntegrableOn w (Set.Ioo 0 (d:ℝ)))
    (e : ∀ t ∈ Set.Ioo 0 (d:ℝ), conj (w ((d:ℝ)-t)) = w t) :
    IsSelfAdjoint (slab A B d w) := by
  change adjoint (slab A B d w) = _
  rw [slab_adjoint A B d h h e,show adjoint B = B from b]

theorem slab_mean_symmetric (b : IsSelfAdjoint B) : IsSelfAdjoint (slabMean A B d) := by
  have h := slab_symmetric A B d b (slab_one d) (fun _ _ => map_one _)
  unfold IsSelfAdjoint
  rw [slabMean,star_smul,star_trivial,h]

lemma slab_mean_short : ‖slabMean A B d‖ ≤ ‖B‖ := by
  have h := slab_norm A B d (slab_one d)
  rw [integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioo,sub_zero,
    max_eq_left (NNReal.coe_nonneg d),norm_one,smul_eq_mul,mul_one] at h
  rw [slabMean,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
  rcases (show 0 ≤ d from bot_le).eq_or_lt with p|p
  · simp [← p]
  rw [inv_mul_le_iff₀ (NNReal.coe_pos.mpr p)]
  exact h

end Transfer

#print axioms Transfer.reflect_integral
#print axioms Transfer.place_reflection
#print axioms Transfer.slab_adjoint
#print axioms Transfer.slab_symmetric
#print axioms Transfer.slab_mean_symmetric
#print axioms Transfer.slab_mean_short

end YMCS.Torus.WilsonLoop.Time
