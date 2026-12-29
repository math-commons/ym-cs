import DualFrame

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

def coeffAt (a : Letter l M J) :=
  ((scaleHigh s)^deg (high a.val.2))⁻¹ • entry a.val.2 (G a.val.1)

def input : Vertices.Input (Free l M) (Letter l M J) Colour.Triple ℂ where
  S a := supportAt (high a.val.2)
  p a := powerAt (dropLow a)
  pos a := power_pos (dropLow a)
  d a := deg (high a.val.2)
  extra a := (relations (dropLow a)).2
  loc a j := (slotOf (high a.val.2) j).1
  incl _ j := mem_image_of_mem _ (slot_mem _ j)
  coord a j x := x (slotOf (high a.val.2) j).2
  meas _ _ := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) _).measurable
  odd _ _ _ := rfl
  unit _ _ x := PiLp.norm_apply_le x _
  coeff a := pay s q a * coeffAt s G a

lemma physical : YMCS.OutputRow.Physical (input s q G) := by
  intro a i h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨j,t⟩ := slot_surj (high a.val.2) x hx
  exact ⟨j,congrArg Prod.fst t⟩

lemma raw_charge (a : Letter l M J) :
    Real.exp (8*(supportAt (high a.val.2)).card) *
      (‖coeffAt s G a‖ * highRadius s ^ powerAt (dropLow a)) ≤
      weightLoss s * ‖entry a.val.2 (G a.val.1)‖ := by
  have t := positive_high s
  rw [coeffAt,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_right_comm _ ‖_‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (radius_charge s (relations (dropLow a)).2 (support_size (high a.val.2))) (norm_nonneg _)

def boundAt (x : Free l M) (a : RootIndex l M × Key l M J) :=
  falloff s x a.1 * (weightLoss s * ((toll s q a.1).val a.2 * ‖entry a.2 (G a.1)‖))

lemma best (a : Letter l M J) (x : Free l M) (h : x ∈ (input s q G).S a)
    (r : P.r = highRadius s) :
    Real.exp (8*((input s q G).S a).card) * (input s q G).charge P a ≤
      boundAt s q G x a.val := by
  have y := split_pay s q a x h
  have n := highRadius_pos s
  have u := mul_le_mul y (raw_charge s G a) (by positivity)
    (mul_nonneg (Real.exp_pos _).le (SpatialCost.pos _ _))
  refine le_trans (le_of_eq ?_) (u.trans_eq ?_)
  · simp only [Input.charge,input,r,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < pay s q a from Real.exp_pos _)]
    ring
  unfold boundAt
  ring

end
end YMCS.Torus.Vacuum.Slice.TwoFields
