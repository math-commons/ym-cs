import ParityWilsonCurl
import VariationChain
/-!
# Actual logarithm at the trivial field

The first derivative of the entire normalized determinant vanishes.
Consequently its imaginary Hessian is the Hessian of the local phase.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}

def phase (u : Vars N) := (Complex.log (ratio u)).im

lemma log_smooth : ContDiffAt ℝ ω Complex.log (ratio (0 : Vars N)) := by
  rw [ratio_zero]
  exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ

lemma log_linear : D₁ Complex.log 1 = ContinuousLinearMap.id ℝ ℂ := by
  have d := Complex.hasDerivAt_log Complex.one_mem_slitPlane
  rw [inv_one] at d
  refine (d.hasFDerivAt.restrictScalars ℝ).fderiv.trans ?_
  ext x
  simp

theorem phase_smooth : ContDiffAt ℝ ω (phase (N:=N)) 0 :=
  Complex.imCLM.contDiff.contDiffAt.comp 0 (log_smooth.comp _ ratio_smooth)

theorem phase_zero : phase (0 : Vars N) = 0 := by
  simp [phase,ratio_zero]

theorem phase_stationary : D₁ (phase (N:=N)) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change D₁ (Complex.imCLM ∘ (Complex.log ∘ ratio)) (0 : Vars N) v = 0
  rw [comp₁ (log_smooth.comp _ ratio_smooth) Complex.imCLM.contDiff.contDiffAt,
    comp₁ ratio_smooth log_smooth,ratio_stationary]
  simp

theorem phase_hessian (u v : Vars N) :
    D₂ phase 0 u v = D₂ odd 0 u v := by
  change D₂ (Complex.imCLM ∘ (Complex.log ∘ ratio)) 0 u v = D₂ (Complex.imCLM ∘ ratio) 0 u v
  rw [linear₂ _ (log_smooth.comp _ ratio_smooth),linear₂ _ ratio_smooth,
    comp₂ ratio_smooth log_smooth,ratio_stationary,ratio_zero,log_linear]
  simp

theorem phase_coefficient (A : Fields N) :
    D₂ phase 0 (pack N A) (pack N A) / 2 = quadratic N A := by
  rw [phase_hessian]
  rfl

#print axioms phase_smooth
#print axioms phase_zero
#print axioms phase_stationary
#print axioms phase_hessian
#print axioms phase_coefficient
end YMCS.Curvature.Block.Wilson
end
