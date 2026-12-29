import ContourExterior
/-!
# Simultaneous signed and positive comparisons on a single joint measure
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Real
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p c : ℝ}

theorem joint {u w : X → ℂ} {a : X → ℝ} {B : ℝ}
    (i : Integrable u μ) (j : Integrable w μ) (k : Integrable a μ)
    (h : ∀ x, ‖u x - w x‖ ≤ a x)
    (t : (∫ x, a x ∂μ) ≤ B) :
    ‖(∫ x, u x ∂μ) - (∫ x, w x ∂μ)‖ ≤ B ∧
     (∫ x, ‖u x‖ ∂μ) ≤ (∫ x, ‖w x‖ ∂μ) + B := by
  constructor
  · rw [← integral_sub i j]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (i.sub j).norm k h).trans t)
  refine le_trans ?_ (add_le_add_right t _)
  rw [← integral_add j.norm k]
  exact integral_mono i.norm (j.norm.fun_add k) fun x =>
    (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans (h x)))

omit [MeasurableSpace X] in
theorem restrict_difference (S T : Set X) (x : X) (w : X → ℂ) {B : ℝ}
    (pos : 0 ≤ B)
    (a : x ∈ S → x ∉ T → ‖w x‖ ≤ B)
    (b : x ∈ T → x ∉ S → ‖w x‖ ≤ B) :
    ‖S.indicator w x - T.indicator w x‖ ≤ B := by
  by_cases s : x ∈ S <;> by_cases t : x ∈ T
  · simpa only [Set.indicator_of_mem s, Set.indicator_of_mem t,sub_self,norm_zero] using pos
  · simpa only [Set.indicator_of_mem s, Set.indicator_of_notMem t,sub_zero] using a s t
  · simpa only [Set.indicator_of_notMem s, Set.indicator_of_mem t,zero_sub,norm_neg] using b t s
  simpa only [Set.indicator_of_notMem s, Set.indicator_of_notMem t,sub_self,norm_zero] using pos

#print axioms joint
#print axioms restrict_difference

end YMCS.Contour
