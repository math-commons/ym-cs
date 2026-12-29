import TorusMarkRetained
import TorusMarkMoving
/-! Absolute estimate of the restricted integral in terms of the same phase ratio. -/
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
open Real
variable {A B : ℝ}

theorem clipped_norm (β : ℝ) (k : ℤ) (q : 0 ≤ P)
    {f : Field N → ℂ} (h : Continuous f) (w : ∀ U ∉ outside N s, ‖f U‖ ≤ P) :
    ‖trim β k s f‖ ≤ P * ratio N β k := by
  have i := ((density_continuous β k).mul h).integrable_of_hasCompactSupport
    (μ:=prior N) (.of_compactSpace _)
  have j := (density_continuous (N:=N) β k).integrable_of_hasCompactSupport
    (μ:=prior N) (.of_compactSpace _)
  have t : (∫ U, ‖density β k U‖ ∂prior N) ≤ majorant N β k := by
    have z := absolute_pair (N:=N) β k Set.univ
    simp only [absolute,Measure.restrict_univ] at z
    exact Real.le_sqrt_of_sq_le z
  rw [trim,norm_div,ratio,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t q)
  rw [← integral_const_mul,← integral_indicator (outside_meas N s).compl]
  refine integral_mono (i.norm.indicator (outside_meas N s).compl) (j.norm.const_mul P) ?_
  intro U
  change (outside N s)ᶜ.indicator (fun U => ‖density β k U * f U‖) U ≤ P * ‖density β k U‖
  by_cases u : U ∈ (outside N s)ᶜ
  · rw [Set.indicator_of_mem u,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (w _ u) (norm_nonneg _)
  rw [Set.indicator_of_notMem u]
  exact mul_nonneg q (norm_nonneg _)

end YMCS.Marked.Stencil
end
