import CloverShellBlockGridMicro
/-! Bound the first failed cut by a scalar signed variation with its physical power and arbitrary shift displayed. -/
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

lemma initial_cost {d K : ℝ} (f : Comparison.Test N) (β : ℝ) (k : ℤ) (c : ℂ)
    (h : Continuous T) (y : 0 ≤ d) (b : ∀ U, d * ‖T U‖ ≤ K) :
    d * eventCost f (fun U => density β k U * (T U - c)) ≤
      (K + d * ‖c‖) * f.variation (Laws.start N β k) := by
  have z : Continuous (fun U => T U - c) := h.sub continuous_const
  rw [eventCost,Comparison.Test.variation,← integral_const_mul,← integral_const_mul]
  refine integral_mono ((f.weight (inserted_int β k z).norm).const_mul d)
    ((f.weight (density_integrable β k).norm).const_mul _) fun U => ?_
  change d * (‖density β k U * (T U - c)‖ * f.w U) ≤
    (K + d * ‖c‖) * (‖density β k U‖ * f.w U)
  have a : d * ‖T U - c‖ ≤ K + d * ‖c‖ :=
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) y).trans (by rw [mul_add]; exact add_le_add (b _) le_rfl)
  rw [norm_mul,← mul_assoc d _ (f.w U),← mul_assoc (K + _),mul_left_comm d,mul_comm (K + _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (norm_nonneg _)) (f.lo _)
end MarkFlow

end YMCS.Marked.Shell
end
