import CloverResponseCovariance
import CloverResponseDifferentiate
/-! Bilinearity and simultaneous translation for continuous observables. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

lemma pair_comm (β : ℝ) (k : ℤ) (f h : Field N → ℂ) : pair β k f h = pair β k h f := by
  simp only [pair,mul_comm]

lemma pair_sum {ι : Type} [Fintype ι] (F : ι → Field N → ℂ)
    (c : ∀ i, Continuous (F i)) (d : Continuous h) (β : ℝ) (k : ℤ) :
    pair β k (fun U => ∑ i, F i U) h = ∑ i, pair β k (F i) h := by
  simp only [pair,Finset.sum_mul]
  rw [mean_sum (fun i U => F i U*h U) (fun i => (c i).mul d),mean_sum F c,Finset.sum_mul,
    sum_sub_distrib]

lemma pair_scale (β : ℝ) (k : ℤ) (f h : Field N → ℂ) (c : ℂ) :
    pair β k (fun U => c*f U) (fun U => c*h U) = c^2 * pair β k f h := by
  have x (U : Field N) : c*f U*(c*h U) = c^2 * (f U*h U) := by ring
  simp only [pair,x,avg_left]
  ring

lemma pair_shift (β : ℝ) (k : ℤ) (b : Continuous f) (d : Continuous h) (v : Site N) :
    pair β k f h = pair β k (fun U => f (slide v U)) (fun U => h (slide v U)) := by
  have t := same_expectation (slide_law v) (fun U => density_slide _ U β k)
  exact congrArg₂ (· - ·) (t (fun U => f U*h U) (b.mul d))
    (congrArg₂ (· * ·) (t f b) (t h d))

end YMCS.Marked.Replicas
end
