import ParityFourthProduct
/-!
# Vacuum subtraction and both disconnected means in the fourth coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
open Torus.WilsonLoop.Marked
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (tag : α → Option (Fin 2)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin 2 ↪ ι) (hit : Support V j tag)


def backgroundTwo := ∫ X, jointTwo V P tag v s X ∂gaussian ι P

def backgroundFour :=
  (∫ X, jointFour V P tag v s X ∂gaussian ι P) -
    vacuumTwo V P tag v s * backgroundTwo V P tag v s -
    (∫ X, meanTwo V P tag v s 0 X ∂gaussian ι P) *
      (∫ X, meanTwo V P tag v s 1 X ∂gaussian ι P)

include row hv
lemma order_vacuum_two :
    sample (highOrder V) (character v hv) 2 (Z V P tag s) = vacuumTwo V P tag v s := by
  rw [Z,← ContinuousLinearMap.integral_comp_comm _ (weight_int V P tag s row)]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => (order_weight V P tag v s row hv X).2.2

include hit
lemma order_pair_two :
    sample (highOrder V) (character v hv) 2 (pair V P s j tag) =
      backgroundTwo V P tag v s := by
  have h := congrArg (sample (highOrder V) (character v hv) 2) (both_eq V P s row j tag hit)
  rw [mul2 _ _ (order_sum V),order_vacuum V P tag v s row hv,one_mul,
    map_add,map_add,map_add,mul2 _ _ (order_sum V),mul1 _ _ (order_sum V),
    mul0 _ _ (order_sum V)] at h
  have m := order_small V P tag v s row hv j hit
  have c := pair_small V P tag v s row hv j hit
  simp only [m 0 0 (.inl (by decide)),m 0 1 (.inl (by decide)),m 1 0 (.inl (by decide)),m 1 1 (.inl (by decide)),
    c 0 (.inl (by decide)),c 1 (.inl (by decide)),zero_mul,mul_zero,add_zero] at h
  rw [both,← ContinuousLinearMap.integral_comp_comm _ (both_int V P tag s row 0 1)] at h
  simp_rw [order_two_raw V P tag v s row hv] at h
  exact h.symm

set_option maxHeartbeats 1100000 in
theorem order_pair_four :
    sample (highOrder V) (character v hv) 4 (pair V P s j tag) =
      backgroundFour V P tag v s := by
  have h := congrArg (sample (highOrder V) (character v hv) 4) (both_eq V P s row j tag hit)
  rw [mul4 _ _ (order_sum V),order_vacuum V P tag v s row hv,
    order_vacuum_two V P tag v s row hv,one_mul,map_add,map_add,map_add,map_add,map_add,
    mul4 _ _ (order_sum V),mul3 _ _ (order_sum V),mul2 _ _ (order_sum V),
    mul1 _ _ (order_sum V),mul0 _ _ (order_sum V)] at h
  have m := order_small V P tag v s row hv j hit
  have c := pair_small V P tag v s row hv j hit
  simp only [m 0 0 (.inl (by decide)),m 0 1 (.inl (by decide)),m 1 0 (.inl (by decide)),m 1 1 (.inl (by decide)),
    c 0 (.inl (by decide)),c 1 (.inl (by decide)),c 3 (.inr (by decide)),
    order_two V P tag v s row hv j hit,order_pair_two V P tag v s row hv j hit,
    zero_mul,mul_zero,add_zero,zero_add] at h
  rw [both,← ContinuousLinearMap.integral_comp_comm _ (both_int V P tag s row 0 1)] at h
  simp_rw [order_four_raw V P tag v s row hv] at h
  rw [backgroundFour,h]
  ring

#print axioms order_vacuum_two
#print axioms order_pair_two
#print axioms order_pair_four
end YMCS.Curvature.Jet.Response
end
