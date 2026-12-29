import CloverShellBlockGridLayers
/-! Charge an unbounded marked density through its local second moment and the original signed variation of the failure event. -/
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
variable {f : Comparison.Test M} {S : Field M → ℂ} {V : Field M → ℝ}

lemma event_square (f : Comparison.Test M) (h : Integrable S (prior M))
    (v : Integrable V (prior M)) (p : ∀ U, 0 ≤ V U)
    (q : ∀ U, f.w U ≠ 0 → ‖S U‖^2 ≤ V U * ‖J.a U‖) :
    (eventCost f S)^2 ≤ (∫ U, V U * f.w U ∂prior M) * f.variation J := by
  have y (U) : Pair (((‖S U‖ * f.w U : ℝ) : ℂ)) (V U * f.w U) (‖J.a U‖ * f.w U) := by
    refine Pair.make (mul_nonneg (p U) (f.lo U)) (mul_nonneg (norm_nonneg _) (f.lo U)) ?_
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,mul_mul_mul_comm (V U),← sq]
    by_cases t : f.w U = 0
    · simp [t]
    exact mul_le_mul_of_nonneg_right (q U t) (sq_nonneg _)
  have d := (Pair.integrate y (f.weight h.norm).ofReal (f.weight v) (f.weight J.ia.norm)).bound
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs] at d
  exact d
end MarkFlow

end YMCS.Marked.Shell
end
