import CloverShellTangentMarks
/-! One local mean with the identical signed normalization as the product. -/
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


def response (k : ℤ) (B ε : ℝ) :=
  readAt (balls l M (B^ε)) (tilt W (√B)⁻¹ (density (l.val*B) k))

def observable (B : ℝ) (y : Site (fine l M)) (a : Label) (x : Modes l M) :=
  Torus.Y (l.val*B) (moved W (√B)⁻¹ x) y a

def localMean (k : ℤ) (B ε : ℝ) (y : Site (fine l M)) (a : Label) :=
  response W k B ε (observable W B y a)

lemma mean_price (p : 0 < B) (r : LinkControl W k B ε c D₁)
    (y : Site (fine l M)) (a : Label) (b : ℝ) (h : ∀ i j k, ‖clover U y i j k‖ ≤ b) :
    let v := mark_size (l.val*B) (16*sizeAt D₁ ε B) b
    ‖localMean W k B ε y a‖ ≤ v ∧
      ‖localMean W k B ε y a - ∫ x, observable W B y a x ∂balls l M (B^ε)‖ ≤
        8*perturbation ε c B * v := by
  have z := signed_marks W p r {()} (fun _ => y) (fun _ => a) (fun _ => 0)
    (fun _ => b) (fun _ _ => h)
  have e : insertionAt W B {()} (fun _ => y) (fun _ => a) (fun _ => 0) =
      observable W B y a := by funext x; simp [insertionAt,observable]
  simpa [e,bill,localMean,response] using z

end
end YMCS.Torus.Vacuum.Comparison
