import CloverResponseLinear
/-! Exchange of two independent copies gives the bilinear covariance, even at a signed level. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

def pair (β : ℝ) (k : ℤ) (f h : Field N → ℂ) :=
  expectation β k (fun U => f U*h U) - expectation β k f * expectation β k h

def twin (β : ℝ) (k : ℤ) (f h : Field N → ℂ) :=
  expectation β k (fun U => expectation β k (fun V =>
    (f U - f V)*(h U - h V)))

lemma inner_pair (z : Z N β k ≠ 0) (b : Continuous f) (d : Continuous h) (U : Field N) :
    expectation β k (fun V => (f U - f V)*(h U - h V)) =
      f U * (h U - expectation β k h) -
        (expectation β k f * h U - expectation β k (fun V => f V*h V)) := by
  simp only [sub_mul]
  rw [avg_sub (f:=fun V => f U * (h U - h V)) (h:=fun V => f V * (h U - h V)) (by fun_prop) (by fun_prop),
    avg_left,avg_sub continuous_const d,avg_const z]
  simp only [mul_sub]
  rw [avg_sub (f:=fun V => f V*h U) (h:=fun V => f V*h V) (by fun_prop) (by fun_prop),avg_right]

theorem twin_identity (z : Z N β k ≠ 0) (b : Continuous f) (d : Continuous h) :
    twin β k f h = 2 * pair β k f h := by
  unfold twin pair
  simp_rw [inner_pair z b d]
  rw [avg_sub (f:=fun U => f U * (h U - expectation β k h))
    (h:=fun U => expectation β k f * h U - expectation β k (fun V => f V*h V))
    (by fun_prop) (by fun_prop),
    avg_sub (f:=fun U => expectation β k f * h U) (by fun_prop) continuous_const,avg_const z,avg_left]
  simp only [mul_sub]
  rw [avg_sub (f:=fun U => f U*h U) (h:=fun U => f U*expectation β k h) (by fun_prop) (by fun_prop),avg_right]
  ring

lemma centered_pair (z : Z N β k ≠ 0) (b : Continuous f) (d : Continuous h) :
    expectation β k (fun U => (f U - expectation β k f)*(h U - expectation β k h)) =
      pair β k f h := by
  simp only [sub_mul]
  rw [avg_sub (f:=fun U => f U * (h U - expectation β k h))
    (h:=fun U => expectation β k f * (h U - expectation β k h)) (by fun_prop) (by fun_prop),
    avg_left,avg_sub d continuous_const,avg_const z,sub_self,mul_zero,sub_zero]
  simp only [mul_sub]
  rw [avg_sub (f:=fun U => f U*h U) (h:=fun U => f U*expectation β k h) (by fun_prop) (by fun_prop),avg_right]
  rfl

end YMCS.Marked.Replicas
end
