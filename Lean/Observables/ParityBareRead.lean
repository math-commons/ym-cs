import ParityBareMask
/-!
# Exact recovery of the clover on the compact chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Ward.Path YMCS.SpatialCost YMCS.RowSubstitution
variable {N : Shape} {β a r t b d : ℝ}

open Real Metric
variable (x : Site N) (F : Series (AngleSlot N))


variable (u : AngleSlot N → ℝ) (hu : ∀ j, |u j| ≤ 1)

theorem restrict_read :
    evaluate (unitPoint u hu) (restrictSeries x F) =
      evaluate (unitPoint (restrictPoint x u) (restrict_le x hu)) F := by
  change Evaluation.test _ _ = Evaluation.test _ _
  refine ((Evaluation.test _).hasSum (local_sum x F)).unique ?_
  refine ((Evaluation.test _).hasSum (reconstruct F)).congr_fun ?_
  intro m
  symm
  rw [localTerm,basis_eval]
  split
  next h =>
    rw [basis_eval]
    congr 1
    change Occurrence.power (fun j => (restrictPoint x u j : ℂ)) m =
      Occurrence.power (fun j => (u j:ℂ)) m
    unfold Occurrence.power Finsupp.prod
    exact prod_congr rfl fun j hj => by simp only [restrictPoint,if_pos (h j hj)]
  next h =>
    push Not at h
    obtain ⟨j,hj,e⟩ := h
    rw [map_zero]
    change Occurrence.power (fun j => (restrictPoint x u j : ℂ)) m * _ = _
    suffices Occurrence.power (fun j => (restrictPoint x u j : ℂ)) m = 0 by rw [this,zero_mul]
    unfold Occurrence.power Finsupp.prod
    exact prod_eq_zero hj (by simp only [restrictPoint,if_neg e,Complex.ofReal_zero,
      zero_pow (Finsupp.mem_support_iff.mp hj)])

lemma restrict_exp (y : Site N) (q : Near x y) (i : Axis) :
    expPoint t (restrictPoint x u) (y,i) = expPoint t u (y,i) := by
  have h : (fun c : Axis => restrictPoint x u ((y,i),c)) = (fun c => u ((y,i),c)) := by
    funext c
    exact if_pos q
  apply Subtype.ext
  change NormedSpace.exp (algebra ((t/2) • (fun c : Axis => restrictPoint x u ((y,i),c)))) =
    NormedSpace.exp (algebra ((t/2) • (fun c : Axis => u ((y,i),c))))
  rw [h]

lemma restrict_Y (p : Label) (read : FieldSeries t b (fun U => Y β U x p) F) :
    FieldSeries t b (fun U => Y β U x p) (restrictSeries x F) := by
  intro w hw ok
  rw [restrict_read x F w ok,read _ ((restrict_norm x).trans hw) (restrict_le x ok)]
  exact Y_local (restrict_exp x w) p

#print axioms restrict_Y
end YMCS.Torus.ParityClover.Bare
end
