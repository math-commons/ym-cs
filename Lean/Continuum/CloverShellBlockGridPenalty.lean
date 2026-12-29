import CloverShellBlockGridRemainder
/-! A positive loss for each companion, evaluated on the centered microscopic insertion with the original partition denominator. -/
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

def penalty (A : Channel N M) (t β : ℝ) (k : ℤ) (T : Field N → ℂ) :=
  let f := fun U => ‖T U - accepted A t β k T‖
  Real.sqrt (rejected A t (fun U => gauge β U * f U) *
    rejected A t (fun U => paired β k U * f U)) / ‖Z N β k‖

theorem penalty_bound (h : Continuous T) (q : capture A t (density β k) ≠ 0)
    (z : Z N β k ≠ 0) :
    ‖expectation β k T - accepted A t β k T‖ ≤ penalty A t β k T := by
  let f := fun U => ‖T U - accepted A t β k T‖
  have i : Continuous f := (h.sub continuous_const).norm
  have v := signed_remainder h q z i i (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun U => (sq (f U)).le)
  rw [← mul_pow] at v
  exact (le_div_iff₀ (norm_pos_iff.mpr z)).mpr (Real.le_sqrt_of_sq_le v)

lemma positive_capture
    (h : rejected A t (gauge β) * rejected A t (paired β k) < ‖Z N β k‖^2) :
    capture A t (density β k) ≠ 0 := by
  have b := loss_squared A (Laws.initial N β k) t
  change ‖Z N β k - capture A t (density β k)‖^2 ≤ _ at b
  intro e
  rw [e,sub_zero] at b
  exact h.not_ge b
end MarkFlow

end YMCS.Marked.Shell
end
