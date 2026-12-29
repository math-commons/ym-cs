import CloverShellBlockGridActive
/-! Multiplication by the signed reduced density cancels the pointwise conditional denominator exactly. -/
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

lemma Active.cancel (a : Active p A β J) (T : Field N → ℂ) :
    (fun V => reducedAt p J V * conditional A β k T V) =
      (Laws.flatSet M p.r₀).indicator
        (fun V => A.send (fun U => density β k U * T U) V / J.a 1) := by
  funext V
  by_cases h : V ∈ Laws.flatSet M p.r₀
  · rw [reducedAt,Set.indicator_of_mem h,Set.indicator_of_mem h,conditional,a.carried,
      div_mul_eq_mul_div,mul_div_cancel₀ _ (a.live V h)]
  rw [reducedAt,Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_mul]

lemma Active.paid (a : Active p A β J) (h : Continuous T) :
    Paid p J (conditional A β k T) := by
  rw [Paid,a.cancel]
  exact ((A.send_int (inserted_int β k h)).div_const _).indicator (Laws.visible _ _)

theorem Active.value (a : Active p A β J) (T : Field N → ℂ) :
    value p J (conditional A β k T) = accepted A p.r₀ β k T := by
  rw [MarkFlow.value,charge,a.cancel,integral_indicator (Laws.visible _ _),integral_div,
    reduced_formula,div_div_div_cancel_right₀ a.origin,accepted,a.capture_eq]
  rfl

lemma Active.nonzero (a : Active p A β J) (q : capture A p.r₀ (density β k) ≠ 0) :
    reducedZ p J ≠ 0 := by
  rw [reduced_formula,← a.capture_eq]
  exact div_ne_zero q a.origin
end MarkFlow

end YMCS.Marked.Shell
end
