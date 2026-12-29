import AnchorCost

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

lemma radius_exact :
    Real.exp 8 * highRadius s = scaleHigh s :=
  mul_div_cancel₀ _ (Real.exp_pos _).ne'

lemma undo (a : Letter l M J) :
    ‖coeffAt s G a‖ * (Real.exp 8 * highRadius s)^deg (high a.val.2) =
      ‖entry a.val.2 (G a.val.1)‖ := by
  have p := positive_high s
  rw [radius_exact,coeffAt,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]

lemma one_anchor (r : P.r = highRadius s) (a : Letter l M J) :
    anchorWeight (input s q G) P (s.r/2) (paid s q G) (span q) a ≤
      weightLoss s * ((toll s q a.val.1).val a.val.2 * ‖entry a.val.2 (G a.val.1)‖) := by
  have t : deg (high a.val.2) - powerAt (dropLow a) = surplus a.val.1 := by
    have u : deg (high a.val.2) = powerAt (dropLow a) + surplus a.val.1 := (relations (dropLow a)).1
    omega
  rw [anchorWeight,pay_tail,r]
  change _ * _ ^ deg (high a.val.2) / highRadius s ^
    (deg (high a.val.2) - powerAt (dropLow a)) ≤ _
  rw [t,mul_assoc,undo,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (residual_cost s (surplus_kind a.val.1))
    (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))

lemma inject_group (a : RootIndex l M) (U : Finset (Letter l M J)) :
    Set.InjOn (fun d : Letter l M J => d.val.2) ↑(U.filter fun d => base d = a) := by
  intro i hi j hj e
  exact Subtype.ext (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)

lemma anchor_sum (r : P.r = highRadius s) (b : Anchors s q C G)
    (U : Finset (Letter l M J)) (i : RootIndex l M) :
    (∑ a ∈ U with base a = i, anchorWeight (input s q G) P (s.r/2) (paid s q G) (span q) a)
      ≤ weightLoss s * max 1 C := by
  let F := (U.filter (fun a => base a = i)).image fun d => d.val.2
  have y := (SpatialCost.converges (toll s q i) (G i)).sum_le_tsum F
    (fun _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (y.trans ((b.price i).trans (le_max_right _ _))) (weightLoss_pos s).le)
  unfold F
  rw [sum_image (inject_group i U),mul_sum]
  refine sum_le_sum (fun a ha => ?_)
  have t : a.val.1 = i := (mem_filter.mp ha).2
  exact (one_anchor s q G r a).trans_eq (by rw [t])

end
end YMCS.Torus.Vacuum.Slice.TwoFields
