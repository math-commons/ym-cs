import CloverShellCascadePhysical
/-! Accepted kernels contract total variation through all later integrations. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

open YMCS.Marked YMCS.Marked.Stencil YMCS.Marked.Shell
variable {N : Shape}

lemma Cut.shrink_norm (d : Cut l M) (h : 0 ≤ t) (q : Integrable F (prior _)) :
    (∫ V, ‖d.applyK t F V‖ ∂prior M) ≤ ∫ U, ‖F U‖ ∂prior (fine l M) := by
  rw [← Cut.exact (l := l) (M := M) h q.norm]
  refine integral_mono (d.int_apply h q).norm ((Cut.whole l M).int_apply h q.norm) fun V => ?_
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (d.fiber h q V).norm ((Cut.whole l M).fiber h q.norm V) fun U => ?_)
  rw [norm_smul,Real.norm_of_nonneg (d.nn _ _ _),smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [Cut.K,Cut.whole,mul_one]
  exact mul_le_of_le_one_right (Cut.kernel_nn _ _ _) (d.hi _ _)

theorem contract_channel (A : Channel N M) {T : Field N → ℂ} (q : Integrable T (prior N)) :
    (∫ V, ‖A.send T V‖ ∂prior M) ≤ ∫ U, ‖T U‖ ∂prior N := by
  induction A with
  | stay => exact le_rfl
  | step before d h ih => exact (d.shrink_norm h (before.send_int q)).trans ih

lemma contract_capture (A : Channel N M) {T : Field N → ℂ} (q : Integrable T (prior N))
    (t : ℝ) : ‖capture A t T‖ ≤ ∫ U, ‖T U‖ ∂prior N :=
  (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral (A.send_int q).norm (.of_forall fun _ => norm_nonneg _)).trans
      (contract_channel A q))

end
end YMCS.Torus.Vacuum.Comparison
