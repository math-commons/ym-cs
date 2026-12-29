import CloverShellRotorWidth
/-! Weighted incident terms are controlled by the same tuned constant as their unweighted versions. -/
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

open YMCS.CountableRows YMCS.Ward.Path
variable [LinearOrder (Free l M)] {μ : Measure (Modes l M)}
    {w v : Free l M → ℝ} {K : ℝ}

lemma incident_width (h : Row (vertices s D₀) P) (a : Growth l M (rateOut s) w)
    (A : Finset (Free l M)) (i : Free l M) (z : Slice.Label l M) :
    Weighted μ (A.erase i) w (w i) (incident (vertices s D₀) P A i z)
      (touch (weightedInput s D₀) P A i z * Marked.Patch.factor P) := by
  have r : 1 ≤ weightAt s z := Real.one_le_exp (mul_nonneg (rate_pos s).le
    (show 0 ≤ width z.val.2 from Metric.diam_nonneg))
  have e : (weightedInput s D₀).S z = (vertices s D₀).S z := rfl
  unfold incident touch
  rw [e]
  split
  next m =>
    refine ((vertex_local _ _ h z).weighted μ (A.erase i) r (grow_support a z i m.2)).mono ?_
    rw [boost]
    have o := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4)
      _).trans (Input.card_weight ((vertices s D₀).S z).card).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right o (mul_nonneg (zero_le_one.trans r)
        ((vertices s D₀).charge_nn P z))) (factor_pos P).le)
    exact le_of_eq (by ring)
  simpa using Weighted.scalar μ (A.erase i) w (w i) 0 le_rfl

end
end YMCS.Torus.Vacuum.Comparison
