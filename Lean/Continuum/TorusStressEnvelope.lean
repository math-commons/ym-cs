import TorusStressExcited
/-! A lower bound for every strict energy difference gives an exponential envelope for the observable. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}

lemma spread_bound (h : HeatList f X) (d : Beyond X μ) (p : 1 ≤ t) (j : ℕ) :
    spread X t 1 j ≤ exp (-μ * (t-1)) * unitWeight X j ^ (1:ℝ) := by
  have u := zero_lt_one.trans_le p
  have b := unit_bounds h j
  rw [spread]
  rcases (h.1 j).eq_or_lt with y|y
  · simp [unitWeight,← y,zero_rpow u.ne']
  rcases (h.2.1 (Nat.zero_le j)).eq_or_lt with r|r
  · simp [unitWeight,r,div_self h.top.ne',(exp_pos _).le]
  have a : (unitWeight X j - 1)^2 ≤ 1 := by nlinarith [b.1,b.2]
  refine (mul_le_of_le_one_right (rpow_nonneg b.1 _) a).trans ?_
  rw [break_power b.1 p,unit_exp h y (t-1)]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (d j ⟨y,r⟩)) (sub_nonneg.mpr p)))
    (rpow_nonneg b.1 _)

lemma upper_contrast (h : HeatList f X) (d : Beyond X μ) (p : 1 ≤ t) :
    contrast f t ≤ (heatMass f X 1)^2 * exp μ * exp (-μ*t) := by
  have u := zero_lt_one.trans_le p
  have b := hasSum_le (spread_bound h d p) (spread_identity h u 1)
    ((heat_mass_sum h one_pos).mul_left (exp (-μ*(t-1))))
  refine (upper_dispersion h u).trans ((mul_le_mul (mass_decrease h one_pos p) b
    (dispersion_nonneg h u _) (mass_pos h one_pos).le).trans_eq ?_)
  rw [show -μ * (t-1) = μ + -μ*t by ring,exp_add]
  ring

end YMCS.Marked.Stress
end
