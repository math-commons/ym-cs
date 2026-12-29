import CloverShellBlockGridShift
import CloverShellBlockGridTilt
/-! Exact centering at the accepted mean leaves only the rejected centered insertion in the error. -/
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

def accepted (A : Channel N M) (t β : ℝ) (k : ℤ) (T : Field N → ℂ) :=
  capture A t (fun U => density β k U * T U) / capture A t (density β k)

lemma inserted_int (β : ℝ) (k : ℤ) (h : Continuous T) :
    Integrable (fun U => density β k U * T U) (prior N) :=
  ((density_continuous _ _).mul h).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma center_null (h : Continuous T) (q : capture A t (density β k) ≠ 0) :
    capture A t (fun U => density β k U * (T U - accepted A t β k T)) = 0 := by
  simp only [mul_sub]
  rw [capture_linear A t (inserted_int β k h) (density_integrable β k),accepted,
    mul_div_cancel₀ _ q,sub_self]

theorem signed_remainder (h : Continuous T) (q : capture A t (density β k) ≠ 0)
    (z : Z N β k ≠ 0) (i : Continuous u) (j : Continuous v)
    (hu : ∀ U, 0 ≤ u U) (hv : ∀ U, 0 ≤ v U)
    (b : ∀ U, ‖T U - accepted A t β k T‖^2 ≤ u U * v U) :
    ‖expectation β k T - accepted A t β k T‖^2 * ‖Z N β k‖^2 ≤
      rejected A t (fun U => gauge β U * u U) * rejected A t (fun U => paired β k U * v U) := by
  have a := split_loss A t β k (h.sub (continuous_const (y:=accepted A t β k T))) i j hu hv b
  simp only [Pi.sub_apply] at a
  rw [center_null h q,sub_zero] at a
  simp only [mul_sub] at a
  rw [integral_sub (inserted_int β k h) ((density_integrable β k).mul_const _),
    integral_mul_const,show (∫ U, density β k U ∂prior N) = Z N β k from rfl] at a
  rw [← mul_pow,← norm_mul,sub_mul,expectation,div_mul_cancel₀ _ z,mul_comm (accepted _ _ _ _ _)]
  exact a
end MarkFlow

end YMCS.Marked.Shell
end
