import JointArgument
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
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

lemma mix_vanish (R : MixedRecipe b y) (i : Letter l M) :
    entry 0 (mixRows R l M i) = 0 := by
  have b₀ : Propagation.Box (0 : MixedIndex l M → ℝ) := fun _ => by simp
  rw [← read_zero _ b₀,mix_read]
  cases i <;> simp [mixValue,show ∀ j : Free l M,
    toSix (0:MixedIndex l M → ℝ) j = 0 from fun _ => rfl,mixed_zero,Angular.get_one]

namespace Realization
def previous (V : SeriesMat l M) (d z ρ : ℝ) (i : Letter l M) :=
  (s.b/ρ) • subst (mixRows P.recipe l M i) (j.together V d z)

include p a f h
theorem previous_price (pr : 0 < ρ) (room : s.b*δ ≤ ρ) :
    Rows (marks l M) (marks l M) P.ha.le 1 (j.previous V d z ρ) := by
  obtain ⟨_,_,_,pos,le,_,_⟩ := id f
  have e := divided _ _ P.ha.le pos (j.together_price p a f h)
  rw [inv_mul_cancel₀ pos.ne'] at e
  intro i
  have k := AbsoluteComposition.move (marks l M) P.ha.le (mixedAt l M) P.ha.le
    {marks l M i} id (dilate δ (mixRows P.recipe l M i)) (δ⁻¹ • j.together V d z)
      (fun _ _ => le_rfl) e
  rw [Set.image_id,← dilate_law pos.le le,smul_inv_smul₀ pos.ne'] at k
  rw [previous,scaleCost,abs_of_pos (div_pos P.recipe.input pr)]
  refine le_trans (mul_le_mul_of_nonneg_left (k.trans
    ((dilate_vanish _ (mix_vanish _ i) pos le).trans
      (mul_le_of_le_one_right pos.le (mix_price _ P.ha.le i))))
      (div_pos P.recipe.input pr).le) ?_
  rwa [div_mul_eq_mul_div,div_le_one pr]
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
