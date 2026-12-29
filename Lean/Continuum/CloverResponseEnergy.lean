import CloverResponseWilson
/-! A real Hilbert estimate for the pure weight. It also controls complex insertions, including the determinant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

def square (β : ℝ) (f : Field N → ℂ) :=
  ∫ U, Torus.gauge β U * ‖f U‖^2 ∂prior N

lemma square_nn (β : ℝ) (f : Field N → ℂ) : 0 ≤ square β f :=
  integral_nonneg fun U => mul_nonneg (gauge_pos β U).le (sq_nonneg _)

lemma square_integrable (β : ℝ) (b : Continuous f) :
    Integrable (fun U => Torus.gauge β U * ‖f U‖^2) (prior N) :=
  ((gauge_continuous _).mul (b.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma sq_integral (β : ℝ) (b : Continuous f) (c : Continuous h) :
    ‖∫ U, density β 0 U * (f U*h U) ∂prior N‖^2 ≤ square β f * square β h := by
  have j : Integrable (fun U => density β 0 U * (f U*h U)) (prior N) :=
    weighted (b.mul c) _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  refine Torus.quadratic (square_nn _ _) (integral_nonneg fun _ => norm_nonneg _) ?_
  intro r
  rw [square,square,← integral_const_mul,← integral_const_mul,
    ← integral_add ((square_integrable β b).const_mul _) (square_integrable β c)]
  refine integral_mono (j.norm.const_mul _) (((square_integrable β b).const_mul _).add
    (square_integrable β c)) (fun U => ?_)
  simp only [zero_density,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (gauge_pos β U).le]
  linarith only [mul_nonneg (gauge_pos β U).le (sq_nonneg (r*‖f U‖ - ‖h U‖))]

def power (β : ℝ) (f : Field N → ℂ) := square β f / ‖Z N β 0‖

lemma power_nn (β : ℝ) (f : Field N → ℂ) : 0 ≤ power β f :=
  div_nonneg (square_nn _ _) (norm_nonneg _)

end YMCS.Marked.Replicas
end
