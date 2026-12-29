import LoopStepOperatorSingular
/-!
# Dyadic Laplace factors and domination below the spectral threshold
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

lemma pow_exp (z : 0 ≤ x) (p : 0 ≤ a) (q : a ≤ 1) :
    x^a * exp (-x) ≤ 1 := by
  have b : x^a ≤ exp x := by
    rcases le_total x 1 with h|h
    · exact (rpow_le_one z h p).trans (one_le_exp_iff.mpr z)
    · exact (rpow_le_rpow_of_exponent_le h q).trans (by rw [rpow_one]; linarith [add_one_le_exp x])
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  exact b

def damping (s t x : ℝ) := t^s * exp (-(t*x))
def step (n : ℕ) := (1/2:ℝ)^n

theorem expense (z : 1 ≤ x) (t : 0 ≤ y) (p : 0 ≤ a) (q : a ≤ 1) (r : s ≤ a) :
    damping a y x ≤ x^(-s) := by
  have v : 0 < x := by linarith
  have d := pow_exp (mul_nonneg t v.le) p q
  rw [mul_rpow t v.le,mul_right_comm] at d
  have u : damping a y x ≤ x^(-a) := by
    rw [rpow_neg v.le,← one_div,le_div_iff₀ (by positivity)]
    exact d
  exact u.trans (rpow_le_rpow_of_exponent_le z (by linarith))

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem cooled (p : 0 < a) (x : ℝ) : Tendsto (fun n => damping a (step n) x) atTop (𝓝 0) := by
  have b := (step_zero.rpow_const (Or.inr p.le))
  have g := ((step_zero.mul_const x).neg.rexp)
  simpa [damping,Real.zero_rpow p.ne'] using b.mul g

end Spectral
end Step

#print axioms Step.Spectral.pow_exp
#print axioms Step.Spectral.expense
#print axioms Step.Spectral.step_pos
#print axioms Step.Spectral.step_zero
#print axioms Step.Spectral.cooled

end YMCS.Torus.WilsonLoop.Time
