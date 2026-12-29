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

namespace Realization
def classic (V : SeriesMat l M) (d z : ℝ) (i : Entries l M) :=
  subst (mixedRows P.recipe j.F i) (j.together V d z)

include p a f h
lemma classic_bound (i : Entries l M) :
    cost (w (marks l M) P.ha.le {placeAt l M i}) (j.classic V d z i) ≤ s.bound := by
  have b₁ := AbsoluteComposition.move (mixedAt l M) P.ha.le (marks l M)
    (add_nonneg g.le g.le) {placeAt l M i} id (j.F i) (mixRows P.recipe l M)
    (fun _ _ => mul_le_mul_of_nonneg_right (by linarith [P.le] : P.α ≤ r+r) dist_nonneg)
    (mix_price P.recipe P.ha.le)
  have b₂ := AbsoluteComposition.move (marks l M) P.ha.le (mixedAt l M)
    P.ha.le {placeAt l M i} id (mixedRows P.recipe j.F i) (j.together V d z)
    (fun _ _ => le_rfl) (fun k => (j.together_price p a f h k).trans f.2.2.2.2.1)
  rw [Set.image_id] at b₁ b₂
  exact b₂.trans (b₁.trans (j.joint.point i))

include hu hx ev
lemma classic_read (hb : 0 < β) :
    YMCS.SeriesGradient.total (j.classic V d z) (glue u x) =
      (Slice.physical E (atField (halfWidth s*d) u,jump O z x) : ℂ) := by
  have b₀ := j.argument_box u x hu hx p a f h O ev
  have hh := glue_box u x hu hx
  have e : YMCS.SeriesGradient.total (j.classic V d z) (glue u x) =
      YMCS.SeriesGradient.total (mixedRows P.recipe j.F) (argumentAt E s P.y d z O u x) := by
    refine sum_congr rfl fun i _ => apply_rows ?_ hh b₀ (j.together_read u x hu hx p f O ev) _
    exact fun i => (ImplicitRows.row_norm _ _ _ _ (j.together_price p a f h) i).trans f.2.2.2.2.1
  have c := interior_region (P.contained p f.1 f.2.1 hu)
  rw [e,argumentAt,point_read P.recipe hb j.joint.value
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr b₀)]
  have h₀ := congrFun (same_slice j.choice c) (jump O z x)
  rw [inverse_coords] at h₀
  exact congrArg Complex.ofReal h₀.symm
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
