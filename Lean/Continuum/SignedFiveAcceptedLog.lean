import SignedFivePowerCriterion
import RankResult
/-! Take the modulus after integrating the accepted complex weight. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

def acceptedMass (k : ℤ) (R : Selection) (q : Mesh 1) :=
  ∫ U, density (beta 1 q.a) k U * ((R q).w U:ℂ) ∂prior q.sides

def acceptedLog (k : ℤ) (R : Selection) (q : Mesh 1) := Real.log ‖acceptedMass k R q‖

lemma accepted_factor (k : ℤ) (R : Selection) (q : Mesh 1) :
    acceptedMass k R q = weighedZ (beta 1 q.a) k (R q) * Z q.sides (beta 1 q.a) k := by
  simp only [acceptedMass,weighedZ,weigh,Torus.expectation,one_mul,div_mul_cancel₀ _ (grid_nz k q)]

lemma physical_norm (k : ℤ) (q : Mesh 1) :
    physicalLog 1 k q = Real.log ‖Z q.sides (beta 1 q.a) k‖ := by
  obtain ⟨e,u⟩ := positive_trace k _ q.counts _ (cell_pos (cell_in q))
  unfold physicalLog
  conv_rhs => rw [e,Complex.norm_real,Real.norm_of_nonneg u.le]

lemma Reliable.mass_limit (a : Reliable k R) (l : L ∈ sizes) :
    Tendsto (fun q => weighedZ (beta 1 q.a) k (R q)) (approach thermalNode L) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (spacing L)
  filter_upwards [a L l 0 0] with q h₀
  rw [norm_sub_rev]
  simpa only [zero_add,pow_one] using h₀.mass

theorem Reliable.log_zero (a : Reliable k R) (l : L ∈ sizes) :
    Tendsto (fun q => acceptedLog k R q - physicalLog 1 k q) (approach thermalNode L) (𝓝 0) := by
  have e := (a.mass_limit l).norm
  rw [norm_one] at e
  have t₀ := e.log one_ne_zero
  rw [Real.log_one] at t₀
  refine t₀.congr' ?_
  filter_upwards [a.live l] with q h₀
  rw [acceptedLog,accepted_factor,norm_mul,physical_norm,
    Real.log_mul (by linarith) (norm_ne_zero_iff.mpr (grid_nz k q)),add_sub_cancel_right]

end YMCS.Marked.Shell.LocalPhase
end
