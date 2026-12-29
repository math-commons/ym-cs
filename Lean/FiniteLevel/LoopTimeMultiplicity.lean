import LoopTimeAction
/-!
# Ribbon transport counted with multiplicity at repeated edges
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open scoped Matrix.Norms.L2Operator

def occurrences (x : Site N) : List Dir → Multiset (Place N)
  | [] => 0
  | d::w => spot x d ::ₘ occurrences (x + (links (1 : Field N)).shift d) w

lemma occurrences_card (x : Site N) (w : List Dir) :
    (occurrences x w).card = w.length := by
  induction w generalizing x with
  | nil => simp [occurrences]
  | cons d w ih => simp [occurrences,ih]

lemma distinct_faces (x : Site N) (w : List Dir) :
    (occurrences x w).toFinset = flags x w := by
  induction w generalizing x with
  | nil => simp [occurrences,flags]
  | cons d w ih => simp [occurrences,flags,ih]

def lengthCost (U : Field N) (e : Place N) := Real.sqrt (2*SiteCut.mark true e U)

lemma sharp_edge (U : Field N) (x : Site N) (d : Dir) :
    (links U).plaquette op x d (2,false) ≤ lengthCost U (spot x d) := by
  let a := SiteCut.mark true (spot x d) U
  let b := (links U).plaquette op x d (2,false)
  have u : 0 ≤ a := mark_nn _ _ _
  change b ≤ Real.sqrt (2*a)
  by_contra! e
  have h := Real.sq_sqrt (show 0 ≤ 2*a by positivity)
  have y := pow_lt_pow_left₀ e (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  let r := (b^2 + 2*a)/8
  have v : 0 < r := by unfold r; linarith
  have z : b ≤ Real.sqrt (4*r) := one_step v _ _ _ (by change a < 2*r; unfold r; linarith)
  have g := pow_le_pow_left₀ (show 0 ≤ b from norm_nonneg _) z 2
  rw [Real.sq_sqrt (by positivity)] at g
  unfold r at g
  linarith

lemma route_cost (U : Field N) (x : Site N) (w : List Dir) :
    op.d ((links U).along x w * U ((links U).endAt x w,2))
      (U (x,2) * (links U).along (x+tick) w) ≤
      ((occurrences x w).map (lengthCost U)).sum := by
  induction w generalizing x with
  | nil => simp [Links.along,Links.endAt,InvariantDistance.zero,occurrences]
  | cons d w ih =>
    let y := x + (links U).shift d
    rw [Links.start,Links.along,Links.along,mul_assoc,add_right_comm x tick]
    refine (op.triangle _
      ((links U).U x d * (U (y,2) * (links U).along (y+tick) w)) _).trans ?_
    rw [op.left,← mul_assoc,← mul_assoc,op.right,occurrences,Multiset.map_cons,
      Multiset.sum_cons,add_comm (lengthCost U _)]
    exact add_le_add (ih y) (sharp_edge _ _ _)

def visits (C : Spatial N) := occurrences C.point C.word
def mass (C : Spatial N) :=
  ∑ e ∈ (visits C).toFinset, ((visits C).count e:ℝ)^2

lemma trace_cost (U : Field N) (C : Spatial N) :
    ‖(insertion C 0).fn U - (insertion C 1).fn U‖ ≤
      ∑ e ∈ (visits C).toFinset, ((visits C).count e:ℝ) * lengthCost U e := by
  let g := U (C.point,2)
  let X := C.hol U
  let Y := C.hol (shiftBy 1 U)
  have t := route_cost U C.point C.word
  rw [C.closes,← slide,Finset.sum_multiset_map_count] at t
  simp only [nsmul_eq_mul] at t
  change op.d (X*g) (g*Y) ≤ _ at t
  rw [← op.right g⁻¹,mul_inv_cancel_right] at t
  have a := (half_trace_diff X (g*Y*g⁻¹)).trans t
  have e : (g*Y*g⁻¹).val.trace = Y.val.trace := conjugated_trace _ _
  rw [e] at a
  rw [insertion_zero,← zero_add (1:Stamp N),← shifted_value,insertion_zero]
  exact a

theorem trace_action (U : Field N) (C : Spatial N) :
    ‖(insertion C 0).fn U - (insertion C 1).fn U‖^2 ≤
      mass C * (2 * action (visits C).toFinset U) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (trace_cost U C) 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  unfold mass lengthCost action
  conv_rhs => rhs; rw [mul_sum]
  refine congrArg (mass C * ·) (sum_congr rfl fun e _ => ?_)
  exact Real.sq_sqrt (mul_nonneg (by norm_num) (mark_nn _ _ _))

end Ribbon

#print axioms Ribbon.occurrences_card
#print axioms Ribbon.distinct_faces
#print axioms Ribbon.sharp_edge
#print axioms Ribbon.route_cost
#print axioms Ribbon.trace_cost
#print axioms Ribbon.trace_action

end YMCS.Torus.WilsonLoop.Time
