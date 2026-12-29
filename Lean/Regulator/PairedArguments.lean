import IncomingAngles
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

theorem pair (a : Rows (fineMark M) (fineMark M) hr c T) (e : c ≤ 1)
    (v : Rows loc (rawMark l M) hr d X) (u : d ≤ 1) (z : 0 ≤ c) (y : 0 ≤ d) :
    Rows (marks l M) (rawMark l M) hr (1/2) (straight l M) ∧
    Rows (marks l M) (rawMark l M) hr (1/2) (packed X T) ∧
    Rows (marks l M) (rawMark l M) hr (d+c) (packed X T - straight l M) := by
  have p : |(1:ℝ)/4| = 1/4 := abs_of_pos (by norm_num)
  have q : |(1:ℝ)/2| = 1/2 := abs_of_pos (by norm_num)
  have f := packed_shift hr a e v
  refine ⟨?_,?_,?_⟩
  · rintro (i|i)
    · simp [straight,zeroCost]
    simp only [straight,marks,Pi.smul_apply,Sum.elim_inr,scaleCost,p,q]
    linarith [half_bound hr l M i]
  · rintro (i|i)
    · simp only [packed,marks,Pi.smul_apply,Sum.elim_inl,scaleCost,p]
      linarith [f i]
    simp only [packed,marks,Pi.smul_apply,Sum.elim_inr,scaleCost,p,q]
    linarith [front_bound hr l a e i]
  rintro (i|i)
  · simp only [packed,straight,marks,Pi.sub_apply,Pi.smul_apply,Sum.elim_inl,Pi.zero_apply,
      smul_zero,sub_zero,scaleCost,p]
    linarith [f i]
  simp only [packed,straight,marks,Pi.sub_apply,Pi.smul_apply,Sum.elim_inr,← smul_sub,front,
    add_sub_cancel_left,scaleCost,p,q]
  linarith [raw_rows hr l a i]

lemma reduce_rate {I J A : Type} [PseudoMetricSpace A] [Finite A]
    {p : I → A} {q : J → A} {S : I → Series J}
    {s : ℝ} (hs : 0 ≤ s) (e : s ≤ r) (v : Rows p q hr c S) : Rows p q hs c S := by
  intro i
  refine le_trans (WilsonFree.cost_le _ (w q hr {p i}) ?_ _) (v i)
  intro m
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e Metric.diam_nonneg)

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
