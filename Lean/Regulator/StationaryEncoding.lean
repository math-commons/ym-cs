import RealProjection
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

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}

def inputRows (X : Slot l M → OutputSeries M) (σ t b y : ℝ) :
    MixedIndex l M → OutputSeries M :=
  Sum.elim 0 (fun j => factor b y • transmit X σ t j)

def graph (X : Slot l M → OutputSeries M) (σ t b : ℝ) (v : AngleSlot M → ℝ) :=
  let a := atField (σ*(b/4)*t) v
  (a,continued X (σ*(b/4)) t a)

variable (c : ScoreRows.Chart B hr σ (b/4) t X) (f : 0 < b) (py : 0 < y)
  (ps : 0 < σ) (p : 0 < t) (a : t ≤ 1/2)
include c ps p a in
theorem tight_transmit :
    Rows (marks l M) (rawMark l M) hr σ (transmit X σ t) := by
  rintro (i|i)
  · change cost (w _ hr {loc i}) ((σ/4) • X i) ≤ _
    rw [scaleCost,abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (c.rows i) (by positivity : 0 ≤ σ/4)).trans
      (by linarith)
  change cost (w _ hr {rawMark l M i}) (letter i (↑(σ/4*t))) ≤ σ
  rw [letter,atomCost]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  simpa [w,Finsupp.support_single] using (show σ/4*t ≤ σ by nlinarith)

include c ps p a f py in
lemma input_bound :
    Rows (mixedAt l M) (rawMark l M) hr (factor b y * σ) (inputRows X σ t b y) := by
  have g := factor_pos f py
  rintro (i|i)
  · change cost _ 0 ≤ _
    rw [zeroCost]
    positivity
  change cost (w _ hr {marks l M i}) (factor b y • transmit X σ t i) ≤ _
  rw [scaleCost,abs_of_pos g]
  exact mul_le_mul_of_nonneg_left (tight_transmit c ps p a i) g.le

include c in
theorem input_read (v : AngleSlot M → ℝ) (hv : Propagation.Box v) (e : 0 < σ*(b/4)*t)
    (j : MixedIndex l M) :
    evaluate (unitPoint v hv) (inputRows X σ t b y j) =
      (codeAt y (graph X σ t b v) j:ℂ) := by
  have w₁ : graph X σ t b v = b • jointCL l M (lifted X σ t v) := (convert_pair X v e).symm
  rw [w₁]
  cases j with
  | inl j =>
    change evaluate _ 0 = ((16 * (y⁻¹ * (0:ℝ)) : ℝ):ℂ)
    simp
  | inr j =>
    change evaluate _ (factor b y • transmit X σ t j) = _
    rw [map_smul,transmit_read c hv,Complex.real_smul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have d : ∀ u : Letter l M → ℝ, place l M (b • jointCL l M u,0) (.inr j) = b*u j := by
      intro u
      cases j <;> rfl
    rw [codeAt,encode,_root_.smul_apply,Pi.smul_apply,Pi.smul_apply,d]
    simp only [factor,smul_eq_mul]
    ring

end
end YMCS.Torus.Vacuum.Slice.Continuation
