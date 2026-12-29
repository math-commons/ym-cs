import TorusMarkSine
import Mathlib.Analysis.Complex.RealDeriv
/-! The true level-k Wilson action as the logarithmic derivative of the signed integral. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

def heatSource (U : Field N) : ℂ := -(energy U : ℂ)

lemma source_bounded (N : Shape) : Bounded (heatSource (N:=N)) := by
  have c : Continuous (heatSource (N:=N)) := (Complex.continuous_ofReal.comp energy_continuous).neg
  obtain ⟨D,h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact ⟨c.measurable,max D 0,le_max_right _ _,
    fun U => (h U (Set.mem_univ _)).trans (le_max_left _ _)⟩

lemma tilt_identity (U : Field N) (k : ℤ) (β : ℝ) :
    density 0 k U * Complex.exp ((β:ℂ) * heatSource U) = density β k U := by
  simp only [heatSource,mul_neg,density,Torus.gauge,zero_mul,neg_zero,Real.exp_zero,
    Complex.ofReal_one,one_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul]
  exact mul_comm _ _

lemma inserted_response (N : Shape) (k : ℤ) (β : ℝ) :
    response (prior N) (fun U => density 0 k U * heatSource U) heatSource β =
      ∫ U, density β k U * heatSource U ∂prior N := by
  unfold response
  exact integral_congr_ae (.of_forall fun U => by dsimp only; rw [mul_right_comm,tilt_identity])

lemma raw_derivative (N : Shape) (k : ℤ) (β : ℝ) :
    HasDerivAt (fun t : ℝ => (Z N t k).re)
      (∫ U, density β k U * heatSource U ∂prior N).re β := by
  have h := (derivative (density_integrable 0 k) (source_bounded N) (β:ℂ)).real_of_complex
  have e : (fun t : ℝ => (response (prior N) (density 0 k) heatSource t).re) =
      (fun t : ℝ => (Z N t k).re) := by
    simp only [response,tilt_identity,Z]
  rw [e,inserted_response] at h
  exact h

end YMCS.Marked.Stencil
end
