import FacePrice
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

def linkTotal (U : Field M) := ∑ e, defect (U e)

lemma shifted_count (U : Field M) (j : Axis) (f : Axis → Site M) :
    (∑ i, ∑ x : Site M, defect (U (x + f i,i+j))) = linkTotal U := by
  have d (i : Axis) : (∑ x : Site M, defect (U (x + f i,i+j))) =
      ∑ x : Site M, defect (U (x,i+j)) :=
    Equiv.sum_comp (Equiv.addRight (f i)) (fun x => defect (U (x,i+j)))
  simp_rw [d]
  rw [linkTotal,Fintype.sum_prod_type,sum_comm (f := fun x i => defect (U (x,i)))]
  exact Equiv.sum_comp (Equiv.addRight j) (fun i => ∑ x, defect (U (x,i)))

theorem loop_count (U : Field M) : energy U ≤ 16 * linkTotal U := by
  change (∑ x, ∑ i : Axis, defect (face U x (i+1) (i+2))) ≤ _
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun x _ =>
    face_price U x (i+1) (i+2)))).trans ?_
  simp only [Torus.step,← mul_sum,sum_add_distrib]
  have h (j : Axis) : (∑ i, ∑ x, defect (U (x,i+j))) = linkTotal U := by
    simpa only [add_zero] using shifted_count U j (fun _ => 0)
  rw [h,h,shifted_count U 2 (fun i => Pi.single (i+1) 1),
    shifted_count U 1 (fun i => Pi.single (i+2) 1)]
  exact le_of_eq (by ring)

theorem forest_price (X : Modes l M) :
    linkTotal (displace l M 1 X) ≤ (∑ i, ‖X i‖^2)/2 := by
  rw [linkTotal,sum_div]
  let f (e : Site (fine l M) × Axis) := defect (displace l M 1 X e)
  have t : (∑ e, f e) = ∑ i : Free l M, f i.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (marked l M) f]
    have g (i : {x // marked l M x}) : f i.val = 0 := by
      simp [f,displace,i.property,defect,trace_fin_two]
    simp only [g,sum_const_zero,zero_add]
  refine le_trans (le_of_eq t) (sum_le_sum fun i _ => ?_)
  simpa [f,displace,i.property] using move_charge (X i)

theorem high_energy (X : Modes l M) :
    energy (displace l M 1 X) ≤ 8 * ∑ i, ‖X i‖^2 := by
  linarith only [loop_count (displace l M 1 X),forest_price X]

end
end YMCS.Torus.Vacuum.Comparison
