import RootScaling
/-!
# Images disappear when the number of separations per period grows
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

variable {s : Pair → ℝ} {ρ : ℝ}

namespace Dispersion

lemma period_limit (h : Dispersion s ρ) (p : 0 < ρ) :
    Tendsto (fun a => small (s a)^side a) atTop (𝓝 0) := by
  have q := firstR.atTop_mul_neg (neg_lt_zero.mpr p) (h.log_limit p)
  refine (Real.tendsto_exp_atBot.comp q).congr' ?_
  filter_upwards [h.positive p] with a ha
  rw [Function.comp_apply,← mul_assoc,← Nat.cast_mul,Real.exp_nat_mul,
    Real.exp_log (small_pos ha),side]

lemma image_limit (h : Dispersion s ρ) (p : 0 < ρ) :
    Tendsto (fun a => small (s a)^(side a-a.2)) atTop (𝓝 0) := by
  have d := (h.period_limit p).div (h.power_limit p) (exp_pos _).ne'
  rw [zero_div] at d
  refine d.congr' ?_
  filter_upwards [h.positive p,both] with a ha u
  have v : a.2 ≤ side a := Nat.le_mul_of_pos_left _ (by omega)
  rw [Pi.div_apply,div_eq_iff (pow_pos (small_pos ha) a.2).ne',← pow_add,Nat.sub_add_cancel v]

lemma kernel_limit (h : Dispersion s ρ) (p : 0 < ρ) :
    Tendsto (fun a => green (s a) (side a) a.2 / (a.2:ℝ)) atTop (𝓝 (exp (-ρ)/(2*ρ))) := by
  have e := ((h.power_limit p).add (h.image_limit p)).div
    ((h.discr p).mul ((h.period_limit p).const_sub 1)) (by positivity)
  rw [add_zero,sub_zero,mul_one] at e
  apply e.congr'
  filter_upwards with a
  rw [Pi.div_apply,green,denominator,div_div]
  congr 1
  ring

lemma gradient_limit (h : Dispersion s ρ) (p : 0 < ρ) :
    Tendsto (fun a => Odd.gradient (s a) (side a) a.2) atTop (𝓝 (exp (-ρ)/2)) := by
  have e := (((h.vanishes.div_const 4).const_add 1).mul
    (((h.power_limit p).sub (h.image_limit p)).div
      ((h.period_limit p).const_sub 1) (by norm_num))).div_const 2
  rw [zero_div,add_zero,sub_zero,sub_zero,div_one,one_mul] at e
  apply e.congr'
  filter_upwards [h.positive p,both] with a ha u
  have l : 2*a.2 ≤ side a := Nat.mul_le_mul_right _ u.1
  rw [Pi.div_apply,Odd.gradient_formula ha u.2 (by omega)]

#print axioms kernel_limit
#print axioms gradient_limit

end Dispersion

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
