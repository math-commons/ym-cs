import StripComplex
import FacetHistory
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
/-!
# Schwartz energy insertions in the original signed integral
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
def freq (t : ℝ) := ↑(2*π*t) * Complex.I

def oscillate (t x : ℝ) := Complex.exp (freq t * x)

lemma oscillate_eq (t x : ℝ) : oscillate t x = Complex.exp (↑(2*π*t*x)*Complex.I) := by
  rw [oscillate,freq,mul_right_comm,← Complex.ofReal_mul]

lemma oscillate_norm (t x : ℝ) : ‖oscillate t x‖ = 1 := by
  rw [oscillate_eq,Complex.norm_exp_ofReal_mul_I]

def weight (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := 𝓕 ψ

lemma invert (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : ψ x = ∫ t, oscillate t x * weight ψ t := by
  have m := congrArg (fun f : 𝓢(ℝ, ℂ) => f x) (FourierTransform.fourierInv_fourier_eq (F:=𝓢(ℝ, ℂ)) ψ)
  change (𝓕⁻ (weight ψ) : 𝓢(ℝ, ℂ)) x = ψ x at m
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at m
  refine m.symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
  simp only [oscillate_eq,smul_eq_mul,RCLike.inner_apply,starRingEnd_apply,star_trivial]
  ring_nf

def joint (N : Shape) (β : ℝ) (k : ℤ) (Y : Seam.Probe N) (X : Torus.Field N → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (U : Torus.Field N) (t : ℝ) :=
  density β k U * (Y U * oscillate t (X U)) * weight ψ t

theorem joint_integrable (β : ℝ) (k : ℤ) (Y : Seam.Probe N)
    {X : Torus.Field N → ℝ} (a : Continuous X) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (Function.uncurry (joint N β k Y X ψ)) ((prior N).prod MeasureTheory.volume) := by
  have j : Integrable (fun U => density β k U * Y U) (prior N) := ((density_continuous β k).mul Y.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)
  have t : Integrable (⇑(weight ψ)) MeasureTheory.volume := (weight ψ).integrable
  have c : Continuous (Function.uncurry (joint N β k Y X ψ)) := by
    have b := density_continuous (N:=N) β k
    have l := (weight ψ).continuous
    unfold Function.uncurry joint oscillate freq
    fun_prop
  refine (j.mul_prod t).mono c.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp [Function.uncurry,joint,oscillate_norm,mul_assoc]

#print axioms oscillate_eq
#print axioms oscillate_norm
#print axioms invert
#print axioms joint_integrable
end EnergyShell
end Physical
end YMCS.Marked.FiniteLevel.Flow
