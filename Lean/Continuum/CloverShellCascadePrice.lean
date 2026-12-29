import CloverShellCascadeWeighted
/-! The ratio is taken after the first signed integration. It is at most one at level zero. -/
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

lemma outRatio_nonneg (D : Window l M) (τ B : ℝ) (k : ℤ) : 0 ≤ outRatio D τ B k :=
  div_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)

theorem outRatio_bound (D : Window l M) (p : 0 ≤ B/τ) (k : ℤ) :
    outRatio D τ B k ≤ (∫ U, ‖density (l.val*B) k U‖ ∂prior (fine l M)) /
        ‖Z (fine l M) (l.val*B) k‖ := by
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact (setIntegral_le_integral (mass_int D p k).norm (.of_forall fun _ => norm_nonneg _)).trans
    (D.cut.shrink_norm p (density_integrable _ _))

theorem outRatio_pure (D : Window l M) (p : 0 ≤ B/τ) : outRatio D τ B 0 ≤ 1 := by
  apply (outRatio_bound D p 0).trans
  have e : (∫ U, ‖density (l.val*B) 0 U‖ ∂prior (fine l M)) = (Z (fine l M) (l.val*B) 0).re := by
    simp only [Z,density,determinant,Int.natAbs_zero,pow_zero,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (gauge_pos _ _).le,integral_complex_ofReal,
      Complex.ofReal_re]
  rw [e]
  exact div_le_one_of_le₀ (Complex.re_le_norm _) (norm_nonneg _)

lemma kept_cost (p : 0 ≤ B/τ) {u : Field M → ℂ} (m : Measurable u)
    (q : ∀ V, flat (radius B) V → ‖u V‖ ≤ H) :
    (∫ V, ‖kept D τ B k u V‖ ∂prior M) / ‖Z (fine l M) (l.val*B) k‖ ≤
      outRatio D τ B k * H := by
  have h := kept_int (D := D) (k := k) p m q
  rw [kept,integrable_indicator_iff (Laws.visible M _)] at h
  simp only [kept,norm_indicator_eq_indicator_norm,integral_indicator (Laws.visible M _)]
  rw [outRatio,div_mul_eq_mul_div,← integral_mul_const]
  refine div_le_div_of_nonneg_right (setIntegral_mono_on h.norm
    ((mass_int D p k).norm.mul_const H).integrableOn (Laws.visible M _) ?_) (norm_nonneg _)
  intro V v
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (q _ v) (norm_nonneg _)

end
end YMCS.Torus.Vacuum.Comparison
