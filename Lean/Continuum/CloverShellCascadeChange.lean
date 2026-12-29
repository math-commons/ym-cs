import CloverShellCascadeReturn
import CloverShellCascadeChoice
/-! Quantitative passage to the full normalized signed expectation. -/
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

theorem routed_change (h : Located D τ B ε k c K r) (p : 0 ≤ B/τ)
    (m : Continuous F) {u : Field M → ℂ} (j : Measurable u)
    (q : ∀ V, flat (radius B) V → ‖windowMean D τ B k V F - u V‖ ≤ H) :
    ‖expectation (l.val*B) k F - routed D τ B p k F u‖ ≤ outRatio D τ B k * H := by
  let f := fun V => windowMean D τ B k V F
  have v : Measurable f := (D.cut.meas_apply _ ((density_continuous _ _).mul m).measurable).div
    (mass_meas D τ B k)
  have i : Integrable (kept D τ B k f) (prior M) := by
    refine ((D.cut.int_apply p (inserted_int (l.val*B) k m)).indicator (Laws.visible M (radius B))).congr
      (Eventually.of_forall fun V => ?_)
    by_cases w : V ∈ Laws.flatSet M (radius B)
    · obtain ⟨g,U,Z,t,_⟩ := h V w
      rw [kept,Set.indicator_of_mem w,Set.indicator_of_mem w]
      exact (mul_div_cancel₀ _ t.1).symm
    rw [kept,Set.indicator_of_notMem w,Set.indicator_of_notMem w]
  have a : kept D τ B k u = fun V => kept D τ B k f V - kept D τ B k (f-u) V := by
    funext V
    by_cases w : V ∈ Laws.flatSet M (radius B) <;> simp [kept,w,mul_sub]
  rw [split_window h p m,routed,routed,← sub_div,add_sub_add_right_eq_sub,a,
    integral_sub i (kept_int p (v.sub j) q),norm_div]
  change ‖(∫ V, kept D τ B k f V ∂prior M) - _‖ / _ ≤ _
  rw [sub_sub_cancel]
  exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)).trans
    (kept_cost p (v.sub j) q)

end
end YMCS.Torus.Vacuum.Comparison
