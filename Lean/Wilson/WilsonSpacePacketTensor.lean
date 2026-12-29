import WilsonSpacePacketLimits
/-!
# Norm factorization of a two-variable thermal test
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

variable {K K' : ℝ × ℝ → ℂ} {f j : ℝ → ℂ}

lemma L2_square {A : Type} [MeasurableSpace A] {μ : Measure A}
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {f : A → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have w := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (hf.toLp f)
  rw [RCLike.ofReal_eq_complex_ofReal] at w
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← w,L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

def tens (f j : ℝ → ℂ) (x : ℝ × ℝ) := f x.1 * conj (j x.2)

lemma tens_norm (f j : ℝ → ℂ) (x : ℝ × ℝ) :
    ‖tens f j x‖ ^ 2 = ‖f x.1‖^2 * ‖j x.2‖^2 := by
  rw [tens,norm_mul,RCLike.norm_conj,mul_pow]

theorem tens_L2 (hf : MemLp f 2 clock) (hj : MemLp j 2 clock) :
    MemLp (tens f j) 2 both := by
  have h : AEStronglyMeasurable (tens f j) both := by
    unfold tens both
    exact (hf.1.comp_fst).mul (Complex.continuous_conj.comp_aestronglyMeasurable hj.1.comp_snd)
  rw [memLp_two_iff_integrable_sq_norm h]
  simp_rw [tens_norm]
  exact ((memLp_two_iff_integrable_sq_norm hf.1).mp hf).mul_prod
    ((memLp_two_iff_integrable_sq_norm hj.1).mp hj)

theorem tens_bound (hf : MemLp f 2 clock) (hj : MemLp j 2 clock) :
    ‖(tens_L2 hf hj).toLp _‖ = ‖hf.toLp f‖ * ‖hj.toLp j‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [L2_square,mul_pow,L2_square,L2_square]
  simp_rw [tens_norm]
  exact integral_prod_mul (μ:=clock) (ν:=clock) (fun x => ‖f x‖^2) (fun x => ‖j x‖^2)

#print axioms L2_square
#print axioms tens_L2
#print axioms tens_bound
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
