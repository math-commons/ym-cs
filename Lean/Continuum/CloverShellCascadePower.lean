import CloverShellCascadeCore
/-! The full cost of recentering remains negligible at arbitrary physical powers. -/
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

open Real

lemma highFee_nonneg (l : ℕ+) (n : ℕ) (K ε r L B : ℝ) (v : 0 ≤ H) :
    0 ≤ highFee l n K H ε r L B := by
  unfold highFee spreadPrice factor
  positivity

lemma fee_zero (l : ℕ+) (K H ε p : ℝ) (n : ℕ) (a : 0 < r) (d : 0 < δ) :
    Tendsto (fun B : ℝ => B^p * highFee l n K H ε r (δ*B) B) atTop (𝓝 0) := by
  have u := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+ε*↑(2*n)) (r*δ)
    (mul_pos a d)).const_mul ((2*(2*factor l K 1+H))^n * Real.exp (r*6))
  rw [mul_zero] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B h
  rw [highFee,spreadPrice,Real.rpow_add h,Real.rpow_mul h.le,Real.rpow_natCast,
    neg_mul,mul_assoc r,← mul_assoc 2 (2*factor l K 1+H),mul_pow (2*(2*factor l K 1+H)),pow_mul]
  ring

end
end YMCS.Torus.Vacuum.Comparison
