import TorusMarkUnion
/-! Remove exceptional configurations in the numerator only, keeping the exact signed normalization. -/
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

def trim (β : ℝ) (k : ℤ) (s : ℝ) (f : Field N → ℂ) :=
  (∫ U in (outside N s)ᶜ, density β k U * f U ∂prior N) / Z N β k

lemma diff_trim {f : Field N → ℂ} (h : Continuous f) (β : ℝ) (k : ℤ) (s : ℝ) :
    expectation β k f - trim β k s f =
      (∫ U in outside N s, density β k U * f U ∂prior N) / Z N β k := by
  have i := ((density_continuous β k).mul h).integrable_of_hasCompactSupport
    (μ:=prior N) (.of_compactSpace _)
  change Integrable (fun U => density β k U * f U) (prior N) at i
  rw [expectation,trim,← sub_div,← integral_add_compl (outside_meas N s) i,add_sub_cancel_right]

theorem trim_bound {f : Field N → ℂ} (h : Continuous f) (b : ∀ U, ‖f U‖ ≤ P)
    (β : ℝ) (k : ℤ) (s : ℝ) :
    ‖expectation β k f - trim β k s f‖ ≤ P * absolute β k (outside N s) / ‖Z N β k‖ := by
  let μ := (prior N).restrict (outside N s)
  have i := ((density_continuous β k).mul h).integrable_of_hasCompactSupport
    (μ:=μ) (.of_compactSpace _)
  have j := (density_continuous (N:=N) β k).integrable_of_hasCompactSupport
    (μ:=μ) (.of_compactSpace _)
  rw [diff_trim h,norm_div,absolute,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans (integral_mono i.norm (j.norm.const_mul _) ?_)
  intro U
  change ‖density β k U * f U‖ ≤ P * ‖density β k U‖
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (b U) (norm_nonneg _)

end YMCS.Marked.Stencil
end
