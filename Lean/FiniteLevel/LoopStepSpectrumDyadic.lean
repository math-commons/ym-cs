import LoopStepSpectrumLower
/-!
# Damping at dyadic dates majorizes the target inverse power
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

namespace Spectral
open Real

variable {x y a s : ℝ}

theorem splitting (s a x : ℝ) (n : ℕ) :
    damping s (step n) x = step n ^ (s-a) * damping a (step n) x := by
  rw [damping,damping,← mul_assoc,← rpow_add (step_pos _),sub_add_cancel]

theorem damp_pos (s x : ℝ) (n : ℕ) : 0 < damping s (step n) x :=
  mul_pos (rpow_pos_of_pos (step_pos _) _) (exp_pos _)

lemma step_series (p : 0 < s) : Summable (fun n => step n ^ s) := by
  have b := summable_geometric_of_lt_one
    (rpow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) s)
    (rpow_lt_one (by norm_num) (by norm_num) p)
  refine b.congr ?_
  intro n
  unfold step
  rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (1/2:ℝ)),mul_comm,
    Real.rpow_natCast_mul (by norm_num)]

theorem point_sum (p : 0 < s) (w : 1 ≤ x) :
    Summable (fun n => damping s (step n) x) := by
  refine Summable.of_nonneg_of_le (fun n => (damp_pos _ _ n).le) (fun n => ?_) (step_series p)
  exact mul_le_of_le_one_right (rpow_nonneg (step_pos n).le _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (step_pos _).le (by linarith))))

lemma near (w : 1 ≤ x) :
    ∃ n, x⁻¹ ≤ step n ∧ step n * x ≤ 2 := by
  obtain ⟨n,h,r⟩ := exists_nat_pow_near w (by norm_num : (1:ℝ) < 2)
  refine ⟨n,?_⟩
  unfold step
  rw [one_div,inv_pow]
  refine ⟨one_div_le_one_div_of_le (by positivity) h |> fun t => by simpa using t,?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  rw [← pow_succ]
  exact r.le

lemma majorant (p : 0 < s) (w : 1 ≤ x) :
    x^(-s) ≤ Real.exp 2 * ∑' n, damping s (step n) x := by
  obtain ⟨n,h,r⟩ := near w
  refine le_trans (b := Real.exp 2 * damping s (step n) x) ?_
    (mul_le_mul_of_nonneg_left ((point_sum p w).le_tsum n
      (fun j _ => (damp_pos s x j).le)) (exp_pos _).le)
  rw [rpow_neg_eq_inv_rpow,damping,mul_left_comm,← exp_add]
  exact (rpow_le_rpow (inv_nonneg.mpr (by linarith)) h p.le).trans
    (le_mul_of_one_le_right (rpow_nonneg (step_pos _).le _)
      (one_le_exp_iff.mpr (by linarith)))

end Spectral
end Step

#print axioms Step.Spectral.splitting
#print axioms Step.Spectral.damp_pos
#print axioms Step.Spectral.step_series
#print axioms Step.Spectral.point_sum
#print axioms Step.Spectral.near
#print axioms Step.Spectral.majorant

end YMCS.Torus.WilsonLoop.Time
