import CloverResponseCovariance
/-! Common response formula for the signed two-point function and the coupling derivative. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

open YMCS.MarkedIntegral

lemma bounded_mark (d : Continuous f) : Bounded f := by
  obtain ⟨D,h⟩ := isCompact_univ.exists_bound_of_continuousOn d.continuousOn
  exact ⟨d.measurable,max D 0,le_max_right _ _,
    fun U => (h U (Set.mem_univ _)).trans (le_max_left _ _)⟩

def perturbed (β : ℝ) (k : ℤ) (f h : Field N → ℂ) (z : ℂ) :=
  response (prior N) (fun U => density β k U * f U) h z /
    response (prior N) (density β k) h z

lemma tilt_slope (z : Z N β k ≠ 0) (b : Continuous f) (d : Continuous h) :
    HasDerivAt (perturbed β k f h) (pair β k f h) 0 := by
  have q : response (prior N) (density β k) h 0 ≠ 0 := by
    rw [unit]
    exact z
  have p := (derivative (weighted b β k) (bounded_mark d) 0).div
    (derivative (density_integrable β k) (bounded_mark d) 0) q
  simp only [unit] at p
  change (∫ U, density β k U ∂prior N) ≠ 0 at z
  unfold perturbed pair expectation Z
  convert p using 1 <;> first | rfl | skip
  simp only [mul_assoc]
  field_simp

lemma driven (β : ℝ) (k : ℤ) (f : Field N → ℂ) (t : ℝ) :
    perturbed β k f heatSource t = expectation (β + t) k f := by
  have h (U : Field N) : density β k U * Complex.exp ((t:ℂ)*heatSource U) =
      density (β + t) k U := by
    simp only [heatSource,mul_neg,density,Torus.gauge,add_mul,neg_add,Real.exp_add,
      Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  simp only [perturbed,response,expectation,Z,mul_right_comm (density β k _) (f _),h]

end YMCS.Marked.Replicas
end
