import CloverShellBlockGridActive
/-! Relative control automatically makes the first conditional insertion integrable against the second signed density. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}

lemma Channel.meas (A : Channel N M) (h : Measurable T) : Measurable (A.send T) := by
  induction A with
  | stay => exact h
  | @step l M s before c hs ih => exact c.meas_apply s ih

lemma conditional_meas (A : Channel N M) (β : ℝ) (k : ℤ) (h : Continuous T) :
    Measurable (conditional A β k T) :=
  (A.meas ((density_continuous β k).mul h).measurable).div
    (A.meas (density_continuous β k).measurable)

lemma Relative.admit_paid {f : Field M → ℂ} (v : Relative p J I ε)
    (a : Paid p J f) (m : Measurable f) : Paid p I f := by
  unfold Paid at *
  refine (a.norm.const_mul (ε+1)).mono'
    ((reduced_integrable p I).aestronglyMeasurable.mul m.aestronglyMeasurable)
    (Eventually.of_forall fun U => ?_)
  simp only [norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [add_mul,one_mul]
  exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans (v U))
end MarkFlow

end YMCS.Marked.Shell
end
