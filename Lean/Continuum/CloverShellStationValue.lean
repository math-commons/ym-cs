import CloverShellStationMetric
/-! The actual chosen branch has an exponentially localized output bound independent of the input scale. -/
set_option autoImplicit false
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


open scoped Matrix.Norms.L2Operator
open Forest (separation)
open Real
variable {V : Field M} {C₀ K S F P : ℝ}


open ScoreRows.Propagation.Assembly.Moving.Retained
variable {E : Branch l M β τ A} {s : Layer t} {n : ℕ}
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)

lemma localized_coordinate (c : LocalChoice B E q d hr σ b t X)
    (pos : 0 < σ*b) (tp : 0 < t) (v : Small q V) (one : Small 1 V)
    (k : 0 ≤ K) (i : Free l M)
    (a : ∀ x j, op.d (V (x,j)) 1 ≤ K * exp (r*separation x (parent l M i.val.1)))
    (j : Axis) :
    |continued X (σ*b) t (Vacuum.coord V) i j| ≤ exp (3*r) / t * K := by
  have w := mul_pos pos tp
  have f := localized_out c.series pos _ (divide_unit w (c.valid _ v))
    (by positivity : 0 ≤ (σ*b*t)⁻¹*(2*K*exp (3*r))) (i,j) (point_ctrl one k w hr (i,j) a)
  change |σ*b*out X _ (i,j)| ≤ _
  rw [abs_mul,abs_of_pos pos]
  apply (mul_le_mul_of_nonneg_left f pos.le).trans
  generalize σ*b = u at pos ⊢
  apply le_of_eq
  field_simp

lemma localized_link (c : LocalChoice B E q d hr σ b t X)
    (pos : 0 < σ*b) (tp : 0 < t) (v : Small q V) (one : Small 1 V)
    (k : 0 ≤ K) (e : Site (fine l M) × Axis)
    (a : ∀ x j, op.d (V (x,j)) 1 ≤ K * exp (r*separation x (parent l M e.1))) :
    op.d (E.center V e) 1 ≤ 3 * (exp (3*r) / t * K) := by
  rw [c.center V v,choose]
  by_cases h : marked l M e
  · have z := tree_iff.mp (raw_tree_point (continued X (σ*b) t (Vacuum.coord V))) ⟨e,h⟩
    change rawPoint _ e = 1 at z
    rw [z,op.zero]
    positivity
  change op.d (curve (fill _ e) 1) 1 ≤ _
  rw [fill,dif_neg h]
  exact Forest.chart_output (by positivity) (localized_coordinate c pos tp v one k ⟨e,h⟩ a)

end
end YMCS.Torus.Vacuum.Slice.Continuation
