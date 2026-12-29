import CloverShellTangentCenter
/-! The cost for a single mark on a center of the fluctuation scale grows only by the square of the window radius. -/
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


def factor (l : ℕ+) (D L : ℝ) := 2 * l.val * (20956*(32*D)+L)^2

lemma mark_scale (l : ℕ+) (p : 0 < B) (D L ε : ℝ) :
    mark_size (l.val*B) (16*sizeAt D ε B) (L*((√B)⁻¹*B^ε)) =
      factor l D L * (B^ε)^2 := by
  have h : ‖((↑((l.val:ℝ)*B) : ℂ)/2)‖ = (l.val:ℝ)*B/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    norm_num
  have e : B * (√B)⁻¹ ^ 2 = 1 := by
    rw [inv_pow,Real.sq_sqrt p.le,mul_inv_cancel₀ p.ne']
  rw [mark_size,h,sizeAt,factor]
  calc
    _ = 2 * ↑l.val * (20956*(32*D)+L)^2 * (B^ε)^2 * (B * (√B)⁻¹ ^ 2) := by ring
    _ = _ := by rw [e,mul_one]

end
end YMCS.Torus.Vacuum.Comparison
