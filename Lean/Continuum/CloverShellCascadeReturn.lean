import CloverShellCascadeReady
/-! Keep the exact rejected signed integrals. The core observable can then be changed separately. -/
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

def defects (D : Window l M) (τ B : ℝ) (p : 0 ≤ B/τ) (T : Field (fine l M) → ℂ) :=
  signedEvent (D.cut.fail p) T +
    signedEvent (Forest.exterior M (radius B)) (D.cut.applyK (B/τ) T)

def routed (D : Window l M) (τ B : ℝ) (p : 0 ≤ B/τ) (k : ℤ)
    (F : Field (fine l M) → ℂ) (u : Field M → ℂ) :=
  ((∫ V, kept D τ B k u V ∂prior M) +
    defects D τ B p (fun U => density (l.val*B) k U * F U)) / Z (fine l M) (l.val*B) k

theorem split_window (h : Located D τ B ε k c K r) (p : 0 ≤ B/τ)
    (m : Continuous F) :
    expectation (l.val*B) k F = routed D τ B p k F (fun V => windowMean D τ B k V F) := by
  let T := fun U => density (l.val*B) k U * F U
  have v := inserted_int (l.val*B) k m
  have i : (∫ V, kept D τ B k (fun V => windowMean D τ B k V F) V ∂prior M) =
      ∫ V in Laws.flatSet M (radius B), D.cut.applyK (B/τ) T V ∂prior M := by
    rw [kept,integral_indicator (Laws.visible _ _)]
    apply setIntegral_congr_fun (Laws.visible _ _)
    intro V w
    obtain ⟨g,U,Z,t,_⟩ := h V w
    exact mul_div_cancel₀ _ t.1
  rw [expectation,routed,i,defects,← signed_step D.cut p v,
    ← signed_last _ (D.cut.int_apply p v)]
  unfold T
  ring

end
end YMCS.Torus.Vacuum.Comparison
