import OutputSubstitution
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

theorem unroll (z : ℝ) (p : 0 < z) (v : AngleSlot M → ℝ) :
    divide z (atField z v) = v := by
  have f : unpack (atField z v) = z • v := rfl
  rw [divide,f,inv_smul_smul₀ p.ne']

theorem convert_pair (X : Slot l M → OutputSeries M) (v : AngleSlot M → ℝ)
    (p : 0 < σ*(b/4)*t) :
    b • jointCL l M (lifted X σ t v) =
      (atField (σ*(b/4)*t) v,
       continued X (σ*(b/4)) t (atField (σ*(b/4)*t) v)) := by
  rw [continued,unroll _ p]
  apply Prod.ext
  · ext j i
    change b*(σ/4*t*v (j,i)) = σ*(b/4)*t*v (j,i)
    ring
  · ext j i
    change b*(σ/4*out X v (j,i)) = σ*(b/4)*out X v (j,i)
    ring

lemma price_output (c : ScoreRows.Chart B hr σ (b/4) t X) (p : 0 < σ*(b/4)*t)
    (v : AngleSlot M → ℝ) :
    ScoreRows.energy l M β τ A (b • jointCL l M (lifted X σ t v)) =
      normalizedAction (β/l.val) (extended c p).output (lift (atField (σ*(b/4)*t) v)) := by
  rw [convert_pair X v p,ScoreRows.energy,testCost,normalizedAction,Branch.output,
    div_eq_inv_mul _ (β/l.val),inv_div]
  change _ = _ * charge _ _ _ _ _ _ (choose X _ _ _)
  rw [choose,inverse_coords]

variable (c : ScoreRows.Chart B hr σ (b/4) t X)
  (s₁ : 0 < σ) (s₂ : σ ≤ 1) (p : 0 < t) (a : t ≤ 1/2)
  {v : AngleSlot M → ℝ} (hv : Propagation.Box v)
  {I : Type} [Fintype I] {F : I → Series (Letter l M)}

include s₁ s₂ p a hv in
theorem read_out (o : 0 < σ*(b/4)*t) (f : Models F b β τ A) :
    (∑ i, evaluate (unitPoint v hv) (subst (F i) (transmit X σ t))) =
      (normalizedAction (β/l.val) (extended c o).output (lift (atField (σ*(b/4)*t) v)) : ℂ) := by
  rw [← price_output c o]
  have w := lifted_box c s₁ s₂ p a hv
  rw [← f _ w]
  refine sum_congr rfl fun i _ => ?_
  rw [← eval_eq,← eval_eq _ _ w]
  exact apply_rows (ImplicitRows.row_norm _ _ _ _ (transmit_price c s₁ s₂ p a))
    hv w (transmit_read c hv) _

end
end YMCS.Torus.Vacuum.Slice.Continuation
