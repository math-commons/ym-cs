import CloverShellRotorPhysical
/-! The physical conditional pair covariance decays faster than every fixed power, uniformly on the flat outgoing core. -/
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

def pairEnvelope (l : ℕ+) (K ε r δ p B : ℝ) :=
  B^p * (2*(factor l K 1*(B^ε)^2)^2 * Real.exp (r*6) * Real.exp (-(r*δ)*B))

lemma pair_zero (l : ℕ+) (K ε p : ℝ) (a : 0 < r) (d : 0 < δ) :
    Tendsto (pairEnvelope l K ε r δ p) atTop (𝓝 0) := by
  have u := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+4*ε) (r*δ) (mul_pos a d)).const_mul
    (2*(factor l K 1)^2 * Real.exp (r*6))
  rw [mul_zero] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B h
  have z : B^(4*ε : ℝ) = (B^ε)^4 := by
    rw [mul_comm,Real.rpow_mul h.le,show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
  rw [pairEnvelope,Real.rpow_add h,z]
  ring

theorem pair_bound (h : Located D τ B ε k c K r) (z : 0 < K)
    (f : flat (radius B) V) (x y : Site (fine l M)) (a j : Torus.Label)
    (s : δ*B ≤ dist (locate y) (locate x)) (p : ℝ) :
    B^p * ‖localCov D τ B k V x y a j‖ ≤ pairEnvelope l K ε r δ p B := by
  obtain ⟨g,U,Z,m,h₀⟩ := h V f
  have q := h₀.center.pos
  refine mul_le_mul_of_nonneg_left ((local_cluster h z f x y a j).trans ?_) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_mul,mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_left s h₀.rate.le)

end
end YMCS.Torus.Vacuum.Comparison
