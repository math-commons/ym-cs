import CloverShellTangentMark
/-! Signed comparison for the true regulator and all clover products at the first Wilson integration. -/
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

def insertionAt (B : ℝ) (S : Finset I) (y : I → Site (fine l M)) (a : I → Label)
    (z : I → ℂ) (x : Modes l M) :=
  ∏ s ∈ S, (Torus.Y (l.val*B) (moved W (√B)⁻¹ x) (y s) (a s) - z s)

def bill (l : ℕ+) (B ε D : ℝ) (S : Finset I) (b : I → ℝ) (z : I → ℂ) :=
  ∏ s ∈ S, (mark_size (l.val*B) (16*sizeAt D ε B) (b s) + ‖z s‖)

theorem signed_marks (p : 0 < B) (r : LinkControl W k B ε c D₁)
    (S : Finset I) (y : I → Site (fine l M)) (a : I → Label) (z : I → ℂ)
    (b : I → ℝ) (h : ∀ s ∈ S, ∀ i j k, ‖clover U (y s) i j k‖ ≤ b s) :
    let μ := balls l M (B^ε)
    let f := insertionAt W B S y a z
    let m := readAt μ (tilt W (√B)⁻¹ (density (l.val*B) k)) f
    ‖m‖ ≤ bill l B ε D₁ S b z ∧
      ‖m - ∫ x, f x ∂μ‖ ≤ 8*perturbation ε c B * bill l B ε D₁ S b z := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI := YMCS.Conditioned.prob (volume : Measure Colour.Triple)
    (show 0 < B^ε by positivity)
  letI : IsProbabilityMeasure (balls l M (B^ε)) := by
    unfold balls YMCS.Conditioned.product
    infer_instance
  have v : ∀ e, Motion (balls l M (B^ε)) (16*sizeAt D₁ ε B) 1
      (fun x => moved W (√B)⁻¹ x e) (U e) := by
    intro e
    rw [Motion,one_mul]
    exact r.2.2.2 e
  exact (marks_paid v r.2.2.1 (l.val*B) S y a z h).integrate r.1 r.2.1

end
end YMCS.Torus.Vacuum.Comparison
