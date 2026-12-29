import CloverShellBlockGridReject
/-! Propagate a subtraction through each accepted kernel before taking the absolute value. -/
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

variable {S : Field N → ℂ}

lemma Channel.send_int (A : Channel N M) (h : Integrable T (prior N)) :
    Integrable (A.send T) (prior M) := A.paid h true

theorem Channel.linear (A : Channel N M) (h : Integrable T (prior N))
    (i : Integrable S (prior N)) (c : ℂ) (V : Field M) :
    A.send (fun U => T U - S U*c) V = A.send T V - A.send S V*c := by
  induction A with
  | stay => rfl
  | @step l M s before cut hs ih =>
    change cut.applyK s (before.send (fun U => T U - S U*c)) V =
      cut.applyK s (before.send T) V - cut.applyK s (before.send S) V*c
    have x := cut.fiber hs (before.send_int h) V
    have y := cut.fiber hs (before.send_int i) V
    rw [Cut.applyK,Cut.applyK,Cut.applyK,← integral_mul_const,← integral_sub x (y.mul_const _)]
    apply integral_congr_ae
    refine Eventually.of_forall fun U => ?_
    simp only [ih,smul_sub,smul_mul_assoc]

lemma capture_linear (A : Channel N M) (t : ℝ) (h : Integrable T (prior N))
    (i : Integrable S (prior N)) (c : ℂ) :
    capture A t (fun U => T U - S U*c) = capture A t T - capture A t S*c := by
  unfold capture
  simp only [A.linear h i c]
  rw [integral_sub (A.send_int h).integrableOn ((A.send_int i).mul_const c).integrableOn,
    integral_mul_const]
end MarkFlow

end YMCS.Marked.Shell
end
