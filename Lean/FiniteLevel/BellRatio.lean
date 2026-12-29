import BellQuadratic
/-!
# Relative error after dividing out the quadratic exponential
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def error (N : Shape) (k : ℤ) (β h : ℝ) (z : ℂ) :=
  tr N k β h z * Complex.exp (-quadratic (speed N k β h) z) - 1

def smallError (N : Shape) (k : ℤ) (β h : ℝ) (z : ℂ) :=
  error N k β h (↑((1:ℝ)/32)*z)

lemma error_entire (N : Shape) (k : ℤ) (β h : ℝ) :
    Differentiable ℂ (smallError N k β h) := by
  have d := entire N k β h
  unfold smallError error quadratic
  fun_prop

lemma error_exp (v : Control N k β h 1) (e : ‖z‖ ≤ 1/2) :
    smallError N k β h z = Complex.exp (logTr N k β h (↑((1:ℝ)/32)*z) -
      quadratic (speed N k β h) (↑((1:ℝ)/32)*z)) - 1 := by
  have x : ‖↑((1:ℝ)/32)*z‖ ≤ 1/32 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32)]
    linarith
  have a : tr N k β h (↑((1:ℝ)/32)*z) ≠ 0 := by
    intro g
    have l := v.close x
    rw [g,zero_sub,norm_neg,norm_one] at l
    linarith
  rw [smallError,error,sub_eq_add_neg (logTr _ _ _ _ _),Complex.exp_add,logTr,Complex.exp_log a]

lemma quad_norm (v : Control N k β h 1) (e : ‖z‖ ≤ R) :
    ‖quadratic (speed N k β h) z‖ ≤ 2048 * R^2 := by
  rw [quadratic,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (nonneg v),norm_pow,
    Complex.norm_ofNat]
  linarith only [mul_le_mul (speed_bound v) (pow_le_pow_left₀ (norm_nonneg _) e 2)
    (sq_nonneg _) (by norm_num)]

lemma error_bound (v : Control N k β h 1) (e : ‖z‖ ≤ R) (b : 0 ≤ β-R*h)
    (m : chord N k β (R*h) ≤ R^2/4) :
    ‖error N k β h z‖ ≤ exp (R^2/4) * exp (2048*R^2) + 1 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_exp,norm_one]
  refine add_le_add ?_ le_rfl
  refine mul_le_mul ((transform_le v.even k v.base v.step b e).trans (exp_le_exp.mpr m))
    (exp_le_exp.mpr ?_) (exp_pos _).le (exp_pos _).le
  exact (Complex.re_le_norm _).trans (by rw [norm_neg];exact quad_norm v e)

#print axioms error_entire
#print axioms error_exp
#print axioms quad_norm
#print axioms error_bound
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
