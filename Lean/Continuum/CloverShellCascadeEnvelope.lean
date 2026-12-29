import CloverShellCascadeMoment
/-! A power of the inverse mesh cannot compensate fixed positive separation. -/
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

def orderEnvelope (l : ℕ+) (K ε r δ p : ℝ) (n : ℕ) (B : ℝ) :=
  B^p * ((2*(factor l K 1*(B^ε)^2))^n * Real.exp (r*6) * Real.exp (-(r*(δ*B))))

lemma order_zero (l : ℕ+) (K ε p : ℝ) (n : ℕ) (a : 0 < r) (d : 0 < δ) :
    Tendsto (orderEnvelope l K ε r δ p n) atTop (𝓝 0) := by
  have u := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+ε*↑(2*n)) (r*δ)
    (mul_pos a d)).const_mul ((2*factor l K 1)^n * Real.exp (r*6))
  rw [mul_zero] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B h
  rw [orderEnvelope,Real.rpow_add h,Real.rpow_mul h.le,Real.rpow_natCast,
    neg_mul,mul_assoc r,← mul_assoc 2,mul_pow (2*factor l K 1),pow_mul]
  ring

end
end YMCS.Torus.Vacuum.Comparison
