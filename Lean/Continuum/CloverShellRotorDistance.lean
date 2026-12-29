import CloverShellRotorCov
/-! Opposite exponential weights on the finite periodic metric cancel exactly site by site. -/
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

variable {N : Shape}

def away (r : ℝ) (x y : Site N) := Real.exp (r * dist (locate y) (locate x))
def toward (r : ℝ) (x y : Site N) := Real.exp (-(r * dist (locate y) (locate x)))

lemma away_lip (p : 0 < r) (x : Site N) : Lip r (away r x) := by
  refine ⟨fun _ => (Real.exp_pos _).le,fun i j => ?_⟩
  unfold away
  rw [← Real.exp_add,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) p.le)

lemma toward_lip (p : 0 < r) (x : Site N) : Lip r (toward r x) := by
  refine ⟨fun _ => (Real.exp_pos _).le,fun i j => ?_⟩
  unfold toward
  rw [← Real.exp_add,dist_comm (locate j) (locate i)]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left
    (dist_triangle (locate i) (locate j) (locate x)) p.le]

lemma dual_exact (r : ℝ) (x y : Site N) : 1 ≤ toward r x y * away r x y := by
  rw [toward,away,← Real.exp_add,neg_add_cancel,Real.exp_zero]

end
end YMCS.Torus.Vacuum.Comparison
