import PulseTest
/-!
# A scale-independent small-perturbation bound for signed partition functions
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {D : ℝ}

lemma Mix.entire (A : Mix I D) : Differentiable ℂ A.eval := by
  unfold Mix.eval
  fun_prop

lemma Mix.small (A : Mix I D) {z : ℂ} (v : D*‖z‖ ≤ 1) :
    ‖A.eval z - A.eval 0‖ ≤ 2*(D*‖z‖) * (A.eval 0).re := by
  simp only [Mix.eval,mul_zero,Complex.exp_zero,mul_one,← sum_sub_distrib,
    Complex.re_sum,Complex.ofReal_re,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (A.nonnegative i), mul_comm (2 * _)]
  have h : ‖(A.z i:ℂ)*z‖ ≤ D * ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (A.cap i) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_le (h.trans v)).trans
    (by linarith only [h])) (A.nonnegative i)

lemma Band.control {f : ℝ → ℂ} {g : ℂ → ℂ} (a : Band D f)
    (d : Differentiable ℂ g) (e : ∀ t, g (angle t) = f t) {z : ℂ} (v : D*‖z‖ ≤ 1) :
    ‖g z - g 0‖ ≤ 2*(D*‖z‖) * (g 0).re := by
  obtain ⟨I,i,F,h⟩ := a
  rw [along_angles d F.entire (fun t => (e t).trans (h t))]
  exact F.small v

#print axioms Mix.small
#print axioms Band.control

end Pulse
end YMCS.Torus.WilsonLoop.Time
