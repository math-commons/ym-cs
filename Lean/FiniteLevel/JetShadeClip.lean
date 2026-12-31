import JetShadeGaussian
import JetRealBase
/-!
# Reading tangent fields at any real background

The identifying series is needed only on the physical integration box.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.BoundMarks

open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    {J : Type} (p : J → Point (fine l M) 1)

variable {n : ℕ} (D : Fin n → A (TwoFields.Key l M J)) (q : Fin n → Site (fine l M))
    (G : TwoFields.Source l M J) (b : Spare P)
open YMCS.Curvature.Jet.Response YMCS.TagMoment

theorem background_mark (u : J → ℂ) (i : Fin n) (d : ℕ) (X : Free l M ⊕ Fin n → Colour.Triple) :
    YMCS.Curvature.Jet.Response.Y (alphabet s p D q G) P tag (TaylorLog.decorate lowPart u (factor s p q)) b i d X =
    WilsonLoop.Marked.piece s P.t u (D i) d (highClip P X) := by
  let put := fun a : Live l M J => (Sum.inr (i,a) : Letters l M J n)
  have hi : Function.Injective put := by
    intro a z v
    exact congrArg Prod.snd (Sum.inr.inj v)
  unfold YMCS.Curvature.Jet.Response.Y YMCS.Curvature.Jet.Response.part
  rw [← hi.tsum_eq]
  · apply tsum_congr
    intro a
    change (if deg (TwoFields.high a.val) = d then
      (if some i = some i then TaylorLog.decorate external u (repay s p q) (i,a) *
        (high s p D q).term P (fun j => X (.inl j)) (i,a) else 0) else 0) = _
    rw [if_pos rfl,highClip_agree s P p D q X,
      term s P p D q (highClip P X) (highClip_mem P X)]
    rfl
  rintro (z|⟨k,a⟩) ne
  · refine False.elim (ne ?_)
    simp [item,tag,idTag]
  by_cases e : k = i
  · subst k
    exact ⟨a,rfl⟩
  refine False.elim (ne ?_)
  simp [item,tag,idTag,e]

#print axioms background_mark
end YMCS.Torus.Vacuum.Slice.BoundMarks
end
