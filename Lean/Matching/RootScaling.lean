import PlanarScaling
/-!
# The screened one-dimensional Green function at transverse momentum of order 1/n
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

variable {s : Pair → ℝ} {ρ : ℝ}

def Dispersion (s : Pair → ℝ) (ρ : ℝ) :=
  Tendsto (fun a => (a.2:ℝ)^2*s a) atTop (𝓝 (ρ^2))

namespace Dispersion

lemma reduce {f : Pair → ℝ} {r : ℝ}
    (h : Tendsto (fun a => (a.2:ℝ)*f a) atTop (𝓝 r)) : Tendsto f atTop (𝓝 0) := by
  refine (h.div_atTop secondR).congr' ?_
  filter_upwards [second.eventually (eventually_gt_atTop 0)] with a ha
  have p : 0 < (a.2:ℝ) := by exact_mod_cast ha
  field_simp

lemma first_order (h : Dispersion s ρ) :
    Tendsto (fun a => (a.2:ℝ)*s a) atTop (𝓝 0) := by
  apply reduce (r:=ρ^2)
  simpa only [Dispersion,sq,mul_assoc] using! h

lemma vanishes (h : Dispersion s ρ) : Tendsto s atTop (𝓝 0) := reduce h.first_order

lemma positive (h : Dispersion s ρ) (p : 0 < ρ) : ∀ᶠ a in atTop, 0 < s a := by
  unfold Dispersion at h
  filter_upwards [h.eventually (lt_mem_nhds (by positivity : 0 < ρ^2))] with a ha
  exact pos_of_mul_pos_right ha (sq_nonneg _)

lemma discr (h : Dispersion s ρ) (p : 0 < ρ) :
    Tendsto (fun a => (a.2:ℝ)*discriminant (s a)) atTop (𝓝 (2*ρ)) := by
  have u := h.first_order.pow 2
  unfold Dispersion at h
  have c := (u.add (h.const_mul 4)).sqrt
  rw [show √((0:ℝ)^2 + 4 * ρ^2) = 2*ρ by
    rw [show (0:ℝ)^2+4*ρ^2=(2*ρ)^2 by ring,sqrt_sq (by positivity)]] at c
  apply c.congr'
  filter_upwards with a
  have e : (a.2:ℝ) * discriminant (s a) =
      √((a.2:ℝ)^2 * (s a ^ 2 + 4 * s a)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (a.2:ℝ)),discriminant]
  rw [e]
  congr 1
  ring

lemma log_limit (h : Dispersion s ρ) (p : 0 < ρ) :
    Tendsto (fun a => (a.2:ℝ) * log (small (s a))) atTop (𝓝 (-ρ)) := by
  have b := h.first_order
  have c := h.discr p
  have u := (b.div_const 2).sub (c.div_const 2)
  have l := ((b.div_const 2).add (c.div_const 2)).neg
  rw [show (0:ℝ)/2 - 2*ρ/2 = -ρ by ring] at u
  rw [show -((0:ℝ)/2 + 2*ρ/2) = -ρ by ring] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [h.positive p] with a ha
    have e : (small (s a))⁻¹ = large (s a) := inv_eq_of_mul_eq_one_right (factor ha.le)
    have v := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (small_pos ha))
      (Nat.cast_nonneg (α:=ℝ) a.2)
    rw [e,large] at v
    linarith only [v]
  filter_upwards [h.positive p] with a ha
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (small_pos ha)) (by positivity)).trans_eq ?_
  unfold small
  ring

theorem power_limit (h : Dispersion s ρ) (p : 0 < ρ) :
    Tendsto (fun a => small (s a)^a.2) atTop (𝓝 (exp (-ρ))) := by
  refine ((Real.continuous_exp.tendsto _).comp (h.log_limit p)).congr' ?_
  filter_upwards [h.positive p] with a ha
  rw [Function.comp_apply,Real.exp_nat_mul,Real.exp_log (small_pos ha)]

#print axioms power_limit

end Dispersion

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
