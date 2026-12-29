import NormalMoment
/-!
# The complex Gaussian recursion with the actual Lebesgue integral
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
open scoped ComplexConjugate
variable {c : ℂ}


theorem step (h : 0 < c.re) (m : ℕ) :
    2 * c * moment c (m+2) = ((m:ℂ)+1) * moment c m := by
  let f (x : ℝ) := (x:ℂ)^(m+1)
  let df (x : ℝ) := ((m:ℂ)+1)*(x:ℂ)^m
  let dg (x : ℝ) := (-2*c)*x*kernel c x
  have hf (x : ℝ) : HasLineDerivAt ℝ f (df x) x 1 := by
    simpa [df] using! (power_deriv m x).hasFDerivAt.hasLineDerivAt 1
  have hg (x : ℝ) : HasLineDerivAt ℝ (kernel c) (dg x) x 1 := by
    simpa [dg] using! (kernel_deriv c x).hasFDerivAt.hasLineDerivAt 1
  have le (x : ℝ) : df x * kernel c x = ((m:ℂ)+1) * ((x:ℂ)^m * kernel c x) := by
    unfold df
    ring
  have ri (x : ℝ) : f x * dg x = (-2*c) * ((x:ℂ)^(m+2) * kernel c x) := by
    unfold f dg
    ring
  have i : Integrable (fun x => df x * kernel c x) := by
    simp_rw [le]
    exact (gauss_int h m).const_mul _
  have j : Integrable (fun x => f x * dg x) := by
    simp_rw [ri]
    exact (gauss_int h (m+2)).const_mul _
  have eq := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (f := f) (f' := df)
    (g := kernel c) (g' := dg) (v := 1) i j (gauss_int h (m+1))
    (fun x _ => hf x) (fun x _ => hg x)
  change (∫ x, f x * dg x) = -∫ x, df x * kernel c x at eq
  simp_rw [le,ri,integral_const_mul] at eq
  simpa [moment] using eq

theorem mean_zero (c : ℂ) : moment c 1 = 0 := by
  have a : -moment c 1 = moment c 1 := by
    have v := integral_neg_eq_self (μ := volume) (fun x : ℝ => (x:ℂ) * kernel c x)
    simpa [kernel,moment, ← integral_neg] using v
  exact neg_eq_self.mp a

#print axioms step
#print axioms mean_zero

end YMCS.Normal
