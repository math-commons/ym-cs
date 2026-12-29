import LoopStepSpinLog
/-!
# A strict exponential barrier for a partially normalized complex contraction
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

namespace Step
open Reference Vacuum.Forest

namespace Gas

def envelope (L c t : ℝ) := L * Real.exp (2*c*t)

theorem small_time {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    Real.exp (-(2*a)) + a ≤ 1 := by
  rw [Real.exp_neg,← le_sub_iff_add_le,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have e := Real.add_one_le_exp (2*a)
  apply le_trans _ (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (by linarith : a ≤ 1)))
  nlinarith

theorem short_secant {L c t h : ℝ} (u : 0 < L) (v : 0 < c) (a : 0 < h) (b : h ≤ 1/(2*c)) :
    envelope L c (t-h) + c * envelope L c t * h ≤ envelope L c t := by
  have x := (le_div_iff₀ (by positivity : 0 < 2*c)).mp b
  have g := small_time (mul_pos v a).le (by linarith only [x] : c*h ≤ 1/2)
  have o := mul_le_mul_of_nonneg_left g (mul_pos u (Real.exp_pos (2*c*t))).le
  unfold envelope
  rw [show 2*c*(t-h) = 2*c*t+ -(2*(c*h)) by ring,Real.exp_add]
  linarith only [o]

theorem before_first {L c t : ℝ} (u : 0 < L) (v : 0 < c) (a : 0 < t)
    (f : ℝ → ℂ)
    (g : ∀ s ∈ Set.Ico (0:ℝ) t, ‖f s‖ < envelope L c s)
    (w : ∀ s ∈ Set.Icc (0:ℝ) t,
      DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ c * envelope L c s) :
    ‖f t‖ < envelope L c t := by
  let h := min t (1/(2*c))
  have hp : 0 < h := lt_min a (by positivity)
  have o : t-h ∈ Set.Ico (0:ℝ) t :=
    ⟨sub_nonneg.mpr (min_le_left ..),sub_lt_self t hp⟩
  have d := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s y => (w s y).1) (C:=c * envelope L c t)
    (fun s y => (w s y).2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left y.2 (by positivity : 0 ≤ 2*c))) u.le) v.le))
    (convex_Icc (0:ℝ) t) ⟨o.1,o.2.le⟩ (Set.right_mem_Icc.mpr a.le)
  rw [sub_sub_cancel,Real.norm_eq_abs,abs_of_pos hp] at d
  have m := norm_le_norm_sub_add (f t) (f (t-h))
  have e := short_secant (t:=t) u v hp (min_le_right ..)
  linarith only [m,e,d,g _ o]

end Gas

end Step

#print axioms Step.Gas.small_time
#print axioms Step.Gas.short_secant
#print axioms Step.Gas.before_first

end YMCS.Torus.WilsonLoop.Time
