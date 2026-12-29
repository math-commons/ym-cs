import CloverShellCascadeCore
/-! A single reference subtraction passes unchanged through the high integration. -/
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

theorem window_single (p : 0 ≤ B/τ) (w : windowMass D τ B k V ≠ 0)
    (x : Site (fine l M)) (a : Torus.Label) (z : ℂ) :
    windowMean D τ B k V (fun U => Torus.Y (l.val*B) U x a - z) =
      muAt D τ B k V x a - z := by
  let f : Field (fine l M) → ℂ := fun U => density (l.val*B) k U * Torus.Y (l.val*B) U x a
  let A : Channel (fine l M) M := .step .stay D.cut p
  have u := A.linear (T := f) (inserted_int _ k (Y_continuous _ _ _))
    (density_integrable (l.val*B) k) z V
  change D.cut.applyK (B/τ) (fun U => f U - density (l.val*B) k U*z) V =
    D.cut.applyK (B/τ) f V - windowMass D τ B k V*z at u
  simp only [muAt,windowMean,mul_sub]
  rw [show (fun U : Field (fine l M) => density (l.val*B) k U * Torus.Y (l.val*B) U x a -
    density (l.val*B) k U*z) = (fun U => f U - density (l.val*B) k U*z) from rfl,
    u,sub_div,mul_div_cancel_left₀ _ w]

lemma singleton_zero (p : 0 ≤ B/τ) (w : windowMass D τ B k V ≠ 0)
    (x : I → Site (fine l M)) (a : I → Torus.Label) (i : I) :
    momentAt D τ B k V {i} x a = 0 := by
  simp only [momentAt,prod_singleton,window_single p w,sub_self]

end
end YMCS.Torus.Vacuum.Comparison
