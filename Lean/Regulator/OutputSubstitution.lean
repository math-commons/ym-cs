import FullInputEnergy
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

def transmit (X : Slot l M → OutputSeries M) (σ t : ℝ) : Letter l M → OutputSeries M :=
  Sum.elim (fun j => (σ/4) • X j) (extRows M (σ/4*t))

def lifted (X : Slot l M → OutputSeries M) (σ t : ℝ) (v : AngleSlot M → ℝ) :=
  Sum.elim ((σ/4) • out X v) ((σ/4*t) • v)

variable (c : ScoreRows.Chart B hr σ (b/4) t X)
  (s₁ : 0 < σ) (s₂ : σ ≤ 1) (p : 0 < t) (a : t ≤ 1/2)
  {v : AngleSlot M → ℝ} (hv : Propagation.Box v)

include c s₁ s₂ p a in
theorem transmit_price :
    Rows (marks l M) (rawMark l M) hr 1 (transmit X σ t) := by
  rintro (i|i)
  · change cost (w _ hr {loc i}) ((σ/4) • X i) ≤ _
    rw [scaleCost,abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (c.rows i) (by positivity : 0 ≤ σ/4)).trans
      (by linarith)
  exact (inputs hr (by positivity : 0 ≤ σ/4*t)
    (mul_le_of_le_one_left p.le (by linarith : σ/4 ≤ 1) |>.trans a) i).trans (by norm_num)

include c s₁ s₂ p a hv in
theorem lifted_box : Propagation.Box (lifted X σ t v) := by
  rintro (i|i)
  · change |σ/4 * out X v i| ≤ 1
    rw [abs_mul,abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (out_bound c v hv i)
      (by positivity : 0 ≤ σ/4)).trans (by linarith)
  change |σ/4*t*v i| ≤ 1
  rw [abs_mul,abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (hv i)).trans
    ((mul_le_of_le_one_left p.le (by linarith : σ/4 ≤ 1)).trans (by linarith))

include c hv in
theorem transmit_read (i : Letter l M) :
    evaluate (unitPoint v hv) (transmit X σ t i) = (lifted X σ t v i : ℂ) := by
  cases i with
  | inl i =>
    have q := c.real v hv i
    rw [transmit,lifted,Sum.elim_inl,Sum.elim_inl,map_smul,Pi.smul_apply,out_eq _ hv]
    rw [readRows] at q
    rw [q,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
  | inr i =>
    rw [transmit,lifted,Sum.elim_inr,Sum.elim_inr,extRows,letter_eval,Pi.smul_apply,
      smul_eq_mul,mul_comm]
    push_cast
    rfl

end
end YMCS.Torus.Vacuum.Slice.Continuation
