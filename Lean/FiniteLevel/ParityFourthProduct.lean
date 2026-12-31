import ParityFourthSupport
/-!
# Extracting the fourth coefficient before normalization at a moving background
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

section
variable {β : Type} (d : (β →₀ ℕ) → ℕ) (u : Evaluation.Value (β →₀ ℕ))
    (add : ∀ x y, d (x+y) = d x + d y) (X Y : Taylor β)

include add
lemma mul3 : sample d u 3 (X*Y) = sample d u 0 X * sample d u 3 Y +
    sample d u 1 X * sample d u 2 Y + sample d u 2 X * sample d u 1 Y +
    sample d u 3 X * sample d u 0 Y := by
  rw [sample_product d u 3 add]
  norm_num [sum_range_succ]

lemma mul4 : sample d u 4 (X*Y) = sample d u 0 X * sample d u 4 Y +
    sample d u 1 X * sample d u 3 Y + sample d u 2 X * sample d u 2 Y +
    sample d u 3 X * sample d u 1 Y + sample d u 4 X * sample d u 0 Y := by
  rw [sample_product d u 4 add]
  norm_num [sum_range_succ]
end

def jointTwo (X : ι → Colour.Triple) :=
  Y V P tag v s 0 1 X * Y V P tag v s 1 1 X

def jointFour (X : ι → Colour.Triple) :=
  let a := fun k => Y V P tag v s 0 k X
  let b := fun k => Y V P tag v s 1 k X
  a 1 * b 3 + a 2 * b 2 + a 3 * b 1 +
    U V P tag v s 1 X * (a 1 * b 2 + a 2 * b 1) + termTwo V P tag v s X * (a 1 * b 1)

include row hv
lemma order_two_raw (X : ι → Colour.Triple) :
    sample (highOrder V) (character v hv) 2
      (weight V P tag s X * (mark V P tag s 0 X * mark V P tag s 1 X)) =
    jointTwo V P tag v s X := by
  have a := (order_weight V P tag v s row hv X).1
  dsimp only at a
  rw [mul2 _ _ (order_sum V),a,one_mul]
  rw [mul2 _ _ (order_sum V),mul1 _ _ (order_sum V),mul0 _ _ (order_sum V)]
  simp only [mark,order_empty V P tag v s row hv,mul_zero,zero_mul,add_zero,zero_add]
  rw [order_part V P tag v s row hv,order_part V P tag v s row hv]
  rfl

set_option maxHeartbeats 700000 in
lemma order_four_raw (X : ι → Colour.Triple) :
    sample (highOrder V) (character v hv) 4
      (weight V P tag s X * (mark V P tag s 0 X * mark V P tag s 1 X)) =
    jointFour V P tag v s X := by
  obtain ⟨a,b,c⟩ := order_weight V P tag v s row hv X
  dsimp only at a b c
  rw [mul4 _ _ (order_sum V),a,b,c,one_mul]
  rw [mul4 _ _ (order_sum V),mul3 _ _ (order_sum V),mul2 _ _ (order_sum V),
    mul1 _ _ (order_sum V),mul0 _ _ (order_sum V)]
  simp only [mark,order_empty V P tag v s row hv,mul_zero,zero_mul,add_zero,zero_add]
  simp only [order_part V P tag v s row hv]
  rfl

#print axioms mul3
#print axioms mul4
#print axioms order_two_raw
#print axioms order_four_raw
end YMCS.Curvature.Jet.Response
end
