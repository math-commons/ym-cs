import CapRecipe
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

theorem resize {F : Field M → ℝ} (h : Paid hr K y β F)
    (p : 0 < b) (e : b ≤ y) : Paid hr K b β F := by
  obtain ⟨L,s,w₁⟩ := h
  have a := p.trans_le e
  have u := div_pos p a
  have v := (div_le_one a).mpr e
  refine ⟨fun i => dilate (b/y) (L i),?_,?_⟩
  · intro i
    have f := dilate_cost u.le v (w (fineMark M) hr {locate i}) (L i) 0
    rw [Degrees.whole,pow_zero,one_mul] at f
    exact f.trans (s i)
  intro x hx
  have t := Degrees.inside x hx (x := b/y) (by rwa [abs_of_pos u])
  have z : atField y ((b/y) • x) = atField b x := by
    rw [atField,atField,map_smul,smul_smul,mul_div_cancel₀ _ a.ne']
  rw [← z,← w₁ _ t]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_eq _ _ hx,dilate_read u.le v,on_ray x _ _ t,eval_eq _ _ t]

lemma in_window (p : 0 < y) {v : AngleSlot M → ℝ} (h : Propagation.Box v)
    (e : y < d) : ‖atField y v‖ < d := by
  apply (field_box (p.trans e)).mpr
  intro i j
  change |y * v (i,j)| < d
  rw [abs_mul,abs_of_pos p]
  exact (mul_le_of_le_one_right p.le (h _)).trans_lt e

end
end YMCS.Torus.Vacuum.Slice.Continuation
