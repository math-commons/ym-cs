import TorusStressRead
/-! After-acceptance logarithms retain enough accuracy to divide by a microscopic length. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}

lemma log_unit (z : ℂ) (b : 1/2 ≤ ‖z‖) : |Real.log ‖z‖| ≤ 2*‖1-z‖ := by
  have i : 0 < ‖z‖ := by linarith
  have l := abs_norm_sub_norm_le (1:ℂ) z
  rw [norm_one,abs_le] at l
  rw [abs_le]
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos i)
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',inv_le_iff_one_le_mul₀ i]
    nlinarith only [l.2,mul_le_mul_of_nonneg_right b (norm_nonneg (1-z))]
  exact (Real.log_le_sub_one_of_pos i).trans (by linarith [l.1,norm_nonneg (1-z)])

def logError (k : ℤ) (R : Selection) (q : Mesh 1) :=
  acceptedLog k R q - physicalLog 1 k q

lemma log_fee (a : Reliable k R) (p : L ∈ sizes) (j : ℕ) :
    ∀ᶠ q in approach thermalNode L, |logError k R q| ≤ 2*q.a^(j+1) := by
  filter_upwards [a.live p,a L p 0 j] with q b r
  rw [logError,acceptedLog,accepted_factor,norm_mul,physical_norm,
    Real.log_mul (by linarith) (norm_ne_zero_iff.mpr (grid_nz k q)),add_sub_cancel_right]
  exact (log_unit _ b).trans (mul_le_mul_of_nonneg_left r.mass zero_le_two)

theorem log_scale (a : Reliable k R) (p : L ∈ sizes) :
    Tendsto (fun q => logError k R q / q.a) (approach thermalNode L) (𝓝 0) := by
  have t := (mesh_axes L).1.const_mul 2
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [log_fee a p 1] with q h
  rw [Real.norm_eq_abs,abs_div,abs_of_pos q.pos,div_le_iff₀ q.pos]
  simpa [sq,mul_assoc] using h

end YMCS.Marked.Stress
end
