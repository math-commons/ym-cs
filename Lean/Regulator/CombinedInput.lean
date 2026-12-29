import CenterTail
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

def HighFits (P : MatrixAllowance l r m H s) (d z δ : ℝ) :=
  0 < d ∧ d ≤ P.cap ∧ 0 < z ∧ 0 < δ ∧ δ ≤ 1 ∧ d ≤ δ ∧ P.y⁻¹ * (z*P.rootFee) ≤ δ

namespace Realization
def together (V : SeriesMat l M) (d z : ℝ) : MixedIndex l M → Series (Letter l M) :=
  Sum.elim (fun i => P.y⁻¹ • highKick V z i) (j.static d)

theorem together_price (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
    (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee) :
    Rows (mixedAt l M) (marks l M) P.ha.le δ (j.together V d z) := by
  obtain ⟨pd,ed,pz,_,_,de,u₀⟩ := f
  rintro (i|i)
  · change cost (w _ _ {loc i}) (P.y⁻¹ • highKick V z i) ≤ _
    rw [scaleCost,abs_of_pos (inv_pos.mpr P.recipe.step)]
    exact (mul_le_mul_of_nonneg_left (kick_price h pz i) (inv_pos.mpr P.recipe.step).le).trans u₀
  exact (j.static_price p a pd ed i).trans de

include hu hx
lemma static_read (p : 0 < t) (pd : 0 < d) (ed : d ≤ P.cap) (i : Letter l M) :
    evaluate (unitPoint _ (glue_box u x hu hx)) (j.static d i) =
      (encode l M P.y (basePoint E (lift (atField (halfWidth s*d) u)),0) (.inr i):ℂ) := by
  have a := ed.trans P.small
  have s₀ := scale_box u hu pd a
  have u₀ := interior_region (P.contained p pd ed hu)
  have k := input_read (y := P.y) j.choice.series _ s₀ (width_pos s p) (.inr i)
  rw [graph_real j.choice (d • u) (congrArg lift (radial_at (halfWidth s) u).symm) u₀] at k
  rw [static,map_smul,extend_read u x hu hx,dilate_read pd.le a,on_ray _ _ _ s₀,send,k]
  rw [codeAt,Pi.smul_apply,Complex.real_smul,smul_eq_mul,← Complex.ofReal_mul,← mul_assoc]
  norm_num
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
