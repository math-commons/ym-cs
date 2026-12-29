import TorusStressResidual
/-! The pressure-free two-time ratio converges to the multiplicity of the largest heat weight. -/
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

def effective (f : ℝ → ℝ) (t : ℝ) := exp (2*f t - f (2*t))

lemma Edge.mass_limit (m : Edge X d) (h : HeatList f X) :
    Tendsto (heatMass f X) atTop (𝓝 (d:ℝ)) := by
  have b := unit_bounds h d
  have v := tendsto_rpow_atTop_of_base_lt_one (unitWeight X d)
    ((by norm_num : (-1:ℝ) < 0).trans_le b.1) ((div_lt_one h.top).mpr m.2.1)
  have e : Tendsto (fun t : ℝ => t-1) atTop atTop :=
    tendsto_atTop.mpr fun r => (eventually_ge_atTop (r+1)).mono fun _ c => by linarith
  have a := ((v.comp e).mul_const (rest (unitWeight X) d 1)).const_add (d:ℝ)
  rw [zero_mul,add_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a ?_ ?_
  · exact (eventually_gt_atTop (0:ℝ)).mono fun _ p => m.mass_lower h p
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t p
  rw [m.split h (zero_lt_one.trans_le p)]
  exact add_le_add_right ((relative_list h).rest_upper d p) _

lemma effective_eq (h : HeatList f X) (t : ℝ) :
    effective f t = heatMass f X t ^ 2 / heatMass f X (2*t) := by
  rw [effective,mass_log h,mass_log h,sq,← exp_add,← exp_sub]
  ring_nf

lemma effective_ge (h : HeatList f X) (p : 0 < t) :
    heatMass f X t ≤ effective f t := by
  rw [effective_eq h,le_div_iff₀ (mass_pos h (by positivity)),sq]
  exact mul_le_mul_of_nonneg_left (mass_decrease h p (by linarith)) (mass_pos h p).le

theorem Edge.effective_limit (m : Edge X d) (h : HeatList f X) :
    Tendsto (effective f) atTop (𝓝 (d:ℝ)) := by
  have p : 0 < (d:ℝ) := by exact_mod_cast m.1
  have b := m.mass_limit h
  have u := b.comp (tendsto_id.const_mul_atTop (show (0:ℝ)<2 by norm_num))
  have e := (b.pow 2).div u p.ne'
  rw [sq,mul_div_cancel_right₀ _ p.ne'] at e
  exact e.congr fun t => (effective_eq h t).symm

end YMCS.Marked.Stress
end
