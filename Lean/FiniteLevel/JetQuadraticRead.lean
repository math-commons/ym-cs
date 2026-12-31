import JetLocalPolar
import JetQuadraticBulk
import JetSourceRead
/-!
# The quadratic bulk insertion in the tagged logarithm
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


theorem quadratic_read (X : Free l M ⊕ Fin n → Colour.Triple) :
    U (alphabet s p D q G) P tag
      (keep (alphabet s p D q G) tag (originFactors s p q)) b 2 X =
    YMCS.Curvature.Jet.Sparse.quadratic (TwoFields.input s p G) P (vacuumFactor s p) (highClip P X) := by
  unfold U YMCS.Curvature.Jet.Response.part YMCS.Curvature.Jet.Sparse.quadratic
  rw [← (show Function.Injective (Sum.inl : TwoFields.Letter l M J → Letters l M J n)
    from Sum.inl_injective).tsum_eq]
  · refine tsum_congr fun a => ?_
    let V := TwoFields.input s p G
    have c : V.term P (highClip P X) a = V.term P (fun j => X (.inl j)) a := by
      have e (i) : Input.clip P (highClip P X i) = highClip P X i :=
        if_pos (by simpa using highClip_mem P X i)
      simp only [Input.term,e]
      rfl
    change (if V.p a = 2 then
      (if none = (none : Option (Fin n)) then
        (if V.p a = 2 ∧ ((none : Option (Fin n)) ≠ none ∨ V.d a = 2) then
         vacuumFactor s p a else 0) * V.term P (fun i => X (.inl i)) a else 0) else 0) =
      if V.p a = 2 ∧ V.d a = 2 then vacuumFactor s p a * V.term P (highClip P X) a else 0
    rw [c]
    by_cases h : V.p a = 2 <;> simp [h,ite_mul]
  rintro (a|z) ne
  · exact ⟨a,rfl⟩
  refine (ne ?_).elim
  simp [item,tag,idTag]

#print axioms quadratic_read
end YMCS.Torus.Vacuum.Slice.BoundMarks
end
