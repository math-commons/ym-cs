import PhasePowers

set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PeriodicCoefficient
noncomputable section
open AbsoluteComposition AbsoluteSeries Occurrence Evaluation
variable {α : Type} [Fintype α] {r B : ℝ}

local instance circleMeas : MeasurableSpace Circle := borel _
local instance circleBorel : BorelSpace Circle := ⟨rfl⟩

def full (α : Type) [Fintype α] : TopologicalSpace.PositiveCompacts (α → Circle) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def uniform (α : Type) [Fintype α] : Measure (α → Circle) := Measure.haarMeasure (full α)

instance : IsProbabilityMeasure (uniform α) where
  measure_univ := Measure.haarMeasure_self (K₀ := full α)

instance : (uniform α).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

lemma off_diagonal {m n : α →₀ ℕ} (h : m ≠ n) :
    (∫ g, phase m g / phase n g ∂uniform α) = 0 := by
  obtain ⟨t,a⟩ := separate h
  let W := (∫ g, phase m g / phase n g ∂uniform α)
  have eq : W = (phase m t / phase n t) * W := by
    unfold W
    nth_rw 1 [← integral_mul_left_eq_self (fun g => phase m g / phase n g) t]
    simp_rw [phase_mul,mul_div_mul_comm,integral_const_mul]
  by_contra b
  apply a
  exact (div_eq_one_iff_eq (phase_ne _ _)).mp
    (mul_right_cancel₀ b (eq.symm.trans (one_mul _).symm))

def wheel (r : ℝ) (g : α → Circle) (j : α) := (r:ℂ)*(g j:ℂ)

omit [Fintype α] in
lemma wheel_size (h : 0 ≤ r) (g : α → Circle) (j : α) : ‖wheel r g j‖ = r := by
  simp [wheel,abs_of_nonneg h]

lemma wheel_eval (r : ℝ) (g : α → Circle) (m : α →₀ ℕ) :
    power (wheel r g) m = (r:ℂ)^(slots m).card * phase m g := by
  have a : (slots m).card = ∑ j, m j := by
    simp [slots,card_sigma,← Finsupp.sum_fintype m (fun _ a => a) (by simp),Finsupp.sum]
  rw [power,Finsupp.prod_fintype _ _ (by simp),a]
  simp only [phase,wheel,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]

end
end YMCS.PeriodicCoefficient
