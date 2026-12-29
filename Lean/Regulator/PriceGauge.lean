import PriceSub
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f : Period → ℝ} {x : ℝ} {M : Shape}

variable {h : Period → ℝ}

lemma Growth.cubes (s : Growth f) :
    Tendsto (fun x : ℝ => f (refPeriod x)/x^3) atTop (𝓝 0) := by
  obtain ⟨C,_,e⟩ := s 1 zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun x : ℝ => 3*C/x) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id)
    ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x g
    exact div_nonneg (e (refPeriod x) (fun _ => g)).1 (pow_nonneg (zero_le_one.trans g) _)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x g
  have t := zero_lt_one.trans_le g
  have b := (e (refPeriod x) (fun _ => g)).2
  rw [div_le_div_iff₀ (by positivity) t]
  exact (mul_le_mul_of_nonneg_right b t.le).trans_eq (by unfold walls refPeriod; ring)

lemma Growth.rate (u : Growth f) (R : ℝ) :
    Tendsto (fun x : ℝ => log (change f R (refPeriod x))/x^3) atTop
      (𝓝 (-(f (refPeriod R)/R^3))) := by
  have z := u.cubes.sub_const (f (refPeriod R)/R^3)
  rw [zero_sub] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
  rw [change,log_exp,show (∏ i, refPeriod x i) = x^3 by simp [refPeriod,Axis],sub_div]
  congr 1
  rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

end
end YMCS.Torus.ObservationGrid
