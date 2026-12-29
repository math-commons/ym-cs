import CloverShellTangentScale
/-! Window exponent may be tuned to each fixed order. -/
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


lemma cost_zero (n : ℕ) (a : (3+2*(n:ℝ))*ε < 1/2) (c C : ℝ) :
    Tendsto (fun B : ℝ => 8*perturbation ε c B * (C*(B^ε)^2)^n) atTop (𝓝 0) := by
  have t : 0 < 1/2 - (3+2*(n:ℝ))*ε := sub_pos.mpr a
  have z := (tendsto_rpow_atTop t).inv_tendsto_atTop.const_mul (8*C^n/c)
  rw [mul_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B p
  have e : B^((3+2*(n:ℝ))*ε : ℝ) = (B^ε)^(3+2*n) := by
    rw [mul_comm,Real.rpow_mul p.le,← Real.rpow_natCast]
    push_cast
    rfl
  rw [Pi.inv_apply,Real.rpow_sub p,e,inv_div,perturbation,Real.sqrt_eq_rpow]
  ring

end
end YMCS.Torus.Vacuum.Comparison
