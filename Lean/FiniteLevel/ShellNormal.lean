import ShellSpatial
import BellConclude
import Mathlib.Probability.Distributions.Gaussian.Real
/-!
# The reference Fourier integral equals standard Gaussian expectation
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

namespace EnergyShell
open scoped FourierTransform SchwartzMap
variable {i : Axis} {a h : ℝ} {ψ : 𝓢(ℝ, ℂ)}
open ProbabilityTheory Bell

lemma reference (t : ℝ) : gaussian 1 (freq t) = charFun (gaussianReal 0 1) (2*π*t) := by
  rw [charFun_gaussianReal,gaussian,Bell.quadratic,freq,mul_pow,Complex.I_sq]
  simp [neg_div]

lemma reference_bound (t : ℝ) : ‖gaussian 1 (freq t)‖ ≤ 1 := by
  rw [reference]
  exact norm_charFun_le_one _

lemma reference_integrable (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun t => gaussian 1 (freq t) * weight ψ t) := by
  have h : Continuous freq := by unfold freq; fun_prop
  exact (weight ψ).integrable.bdd_mul ((gaussian_entire 1).continuous.comp h).aestronglyMeasurable
    (ae_of_all _ reference_bound)

theorem normal_integral (ψ : 𝓢(ℝ, ℂ)) :
    (∫ t, gaussian 1 (freq t) * weight ψ t) = ∫ x, ψ x ∂gaussianReal 0 1 := by
  let f := fun (x t : ℝ) => oscillate t x * weight ψ t
  have a : Continuous (Function.uncurry f) := by
    have b := (weight ψ).continuous
    unfold Function.uncurry f oscillate freq
    fun_prop
  have b : Integrable (fun _ : ℝ => (1:ℂ)) (gaussianReal 0 1) := integrable_const _
  have d : Integrable (Function.uncurry f) ((gaussianReal 0 1).prod MeasureTheory.volume) := by
    refine (b.mul_prod (weight ψ).integrable).mono a.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp [Function.uncurry,f,oscillate_norm]
  trans ∫ x, ∫ t, f x t ∂MeasureTheory.volume ∂gaussianReal 0 1
  · rw [integral_integral_swap d]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [f]
    rw [integral_mul_const,reference,charFun_apply_real]
    simp only [oscillate_eq,Complex.ofReal_mul]
  exact integral_congr_ae (ae_of_all _ fun x => (invert ψ x).symm)

#print axioms reference
#print axioms reference_bound
#print axioms reference_integrable
#print axioms normal_integral
end EnergyShell
end Physical
end YMCS.Marked.FiniteLevel.Flow
