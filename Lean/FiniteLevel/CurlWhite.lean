import CurlAxial
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
/-!
# Orthogonal blocks of real linear observables of standard Gaussian white noise
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma gaussian_inner (x y : E) :
    ∫ z, ⟪x,z⟫ * ⟪y,z⟫ ∂stdGaussian E = ⟪x,y⟫ := by
  have e := covarianceBilin_apply (IsGaussian.memLp_id (stdGaussian E) 2 (by simp)) x y
  rw [covarianceBilin_stdGaussian] at e
  simp [integral_id_stdGaussian] at e
  exact e.symm

lemma gaussian_integrable (x y : E) :
    Integrable (fun z => ⟪x,z⟫ * ⟪y,z⟫) (stdGaussian E) := by
  have a (v : E) : MemLp (fun z => ⟪v,z⟫) 2 (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id.map (innerSL ℝ v)).memLp (by simp)
  exact (a x).integrable_mul (a y)

lemma gaussian_orthogonal {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → E} {y : κ → E}
    (h : ∀ i j, ⟪x i,y j⟫ = 0) :
    IndepFun (fun z i => ⟪x i,z⟫) (fun z j => ⟪y j,z⟫) (stdGaussian E) := by
  let A : E →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i => innerSL ℝ (x i)
  let B : E →L[ℝ] (κ → ℝ) := ContinuousLinearMap.pi fun j => innerSL ℝ (y j)
  apply HasGaussianLaw.indepFun_of_covariance_eval (X:=fun i z => ⟪x i,z⟫)
    (Y:=fun j z => ⟪y j,z⟫)
  · exact IsGaussian.hasGaussianLaw_id.map (A.prod B)
  intro i j
  rw [← covarianceBilin_apply_eq_cov (IsGaussian.memLp_id (stdGaussian E) 2 (by simp)),
    covarianceBilin_stdGaussian]
  exact h i j

#print axioms gaussian_inner
#print axioms gaussian_integrable
#print axioms gaussian_orthogonal

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
