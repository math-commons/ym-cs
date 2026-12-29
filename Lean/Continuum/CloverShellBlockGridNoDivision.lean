import CloverShellBlockGridDrift
import CloverShellBlockGridPenalty
/-! Reconstruct a fine expectation without dividing by the accepted integral. The common scalar shift is arbitrary. -/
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

def omitCost (A : Channel N M) (t β : ℝ) (k : ℤ) (T : Field N → ℂ) :=
  let f := fun U => ‖T U‖
  Real.sqrt (rejected A t (fun U => gauge β U * f U) *
    rejected A t (fun U => paired β k U * f U))

lemma shift_expect (h : Continuous T) (z : Z N β k ≠ 0) (c : ℂ) :
    expectation β k (fun U => T U - c) = expectation β k T - c := by
  simp only [expectation,mul_sub]
  rw [integral_sub (inserted_int _ _ h) ((density_integrable β k).mul_const _),
    integral_mul_const,show (∫ U, density β k U ∂prior N) = Z N β k from rfl,
    sub_div,mul_div_cancel_left₀ _ z]

lemma Active.charge (a : Active p A β J) (T : Field N → ℂ) :
    MarkFlow.charge p J (conditional A β k T) =
      capture A p.r₀ (fun U => density β k U * T U) / J.a 1 := by
  rw [MarkFlow.charge,a.cancel,integral_indicator (Laws.visible _ _),integral_div]
  rfl

theorem Active.estimate (a : Active p A β J) (h : Continuous T) :
    ‖expectation β k T - (J.a 1 / Z N β k) * MarkFlow.charge p J (conditional A β k T)‖ ≤
      omitCost A p.r₀ β k T / ‖Z N β k‖ := by
  have b := split_loss A p.r₀ β k h h.norm h.norm (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun U => (sq ‖T U‖).le)
  rw [a.charge,expectation,div_mul_eq_mul_div,mul_div_cancel₀ _ a.origin,
    ← sub_div,norm_div]
  exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le b) (norm_nonneg _)
end MarkFlow

end YMCS.Marked.Shell
end
