import CloverShellRotorFirst
/-! On every allowed gauge orbit the actual signed Haar quotient is a stationary quotient at a common representative. -/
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

variable {R : Field (fine l M) → ℝ} {E : Branch l M β τ R}
    {w : Allowance} {V₀ : Field M}

def windowMass (D : Window l M) (τ B : ℝ) (k : ℤ) (V₀ : Field M) :=
  D.cut.applyK (B/τ) (density (l.val*B) k) V₀

def windowMean (D : Window l M) (τ B : ℝ) (k : ℤ) (V₀ : Field M) (F : Field (fine l M) → ℂ) :=
  D.cut.applyK (B/τ) (fun U => density (l.val*B) k U * F U) V₀ / windowMass D τ B k V₀

def MatchedWindow (D : Window l M) (B ε : ℝ) (k : ℤ) (V₀ : Field M) :=
  windowMass D τ B k V₀ ≠ 0 ∧
    ∀ F, invariantTest F → windowMean D τ B k V₀ F =
      response W k B ε (fun x => F (moved W (√B)⁻¹ x))

lemma raw_response (F : Field (fine l M) → ℂ) :
    rawHigh W (√B)⁻¹ (B^ε) (fun U => density (l.val*B) k U * F U) /
    rawHigh W (√B)⁻¹ (B^ε) (density (l.val*B) k) =
      response W k B ε (fun x => F (moved W (√B)⁻¹ x)) := by
  unfold response readAt
  congr 1
  unfold rawHigh
  apply integral_congr_ae
  exact Eventually.of_forall fun x => mul_right_comm _ _ _

lemma CenteredControl.nonzero {W} (h : CenteredControl (U := U) (V := V)
    (A := A) (τ := τ) W k B ε c D₁) :
    rawHigh W (√B)⁻¹ (B^ε) (density (l.val*B) k) ≠ 0 := h.law.1.live

end
end YMCS.Torus.Vacuum.Comparison
