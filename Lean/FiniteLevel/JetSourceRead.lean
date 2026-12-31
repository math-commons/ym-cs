import JetLocalRead
import JetClipRead
/-!
# The unmarked letters in the joint chart are the bulk logarithm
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

open YMCS.Curvature.Jet.Sparse

def vacuumFactor := TwoFields.factors s p (fun _ => 0)

lemma vacuum_bound (a : TwoFields.Letter l M J) : ‖vacuumFactor s p a‖ ≤ 1 :=
  origin_disk s p (fun _ : Fin 1 => 0) (.inl a)

theorem grade_read (d : ℕ) (X : Free l M ⊕ Fin n → Colour.Triple) :
    U (alphabet s p D q G) P tag (originFactors s p q) b d X =
    YMCS.Curvature.Jet.Sparse.low (TwoFields.input s p G) P (vacuumFactor s p) (fun i => X (.inl i)) d := by
  unfold U YMCS.Curvature.Jet.Response.part YMCS.Curvature.Jet.Sparse.low
  rw [← (show Function.Injective (Sum.inl : TwoFields.Letter l M J → Letters l M J n)
    from Sum.inl_injective).tsum_eq]
  · refine tsum_congr fun a => ?_
    rfl
  rintro (a|z) ne
  · exact ⟨a,rfl⟩
  refine (ne ?_).elim
  simp [item,tag,idTag]

#print axioms grade_read
end YMCS.Torus.Vacuum.Slice.BoundMarks
end
