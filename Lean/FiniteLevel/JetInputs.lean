import JetPieces
/-!
# The Gaussian polynomials in the unnormalized correction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)

open Torus.WilsonLoop.Marked

def termTwo (X : ι → Colour.Triple) :=
  U V P tag v s 2 X + U V P tag v s 1 X ^ 2 / 2

def firstTwo (i : Fin n) (X : ι → Colour.Triple) :=
  let y := fun d => Y V P tag v s i d X
  y 4 + U V P tag v s 1 X * y 3 + termTwo V P tag v s X * y 2

def bothTwo (i k : Fin n) (X : ι → Colour.Triple) :=
  let y := fun d => Y V P tag v s i d X
  let w := fun d => Y V P tag v s k d X
  y 2 * w 4 + y 3 * w 3 + y 4 * w 2 +
    U V P tag v s 1 X * (y 2 * w 3 + y 3 * w 2) +
    termTwo V P tag v s X * (y 2 * w 2)

section
variable {β : Type} (d : (β →₀ ℕ) → ℕ) (u : Evaluation.Value (β →₀ ℕ))
    (add : ∀ x y, d (x+y) = d x + d y) (X Y : Taylor β)

include add
lemma mul0 : sample d u 0 (X*Y) = sample d u 0 X * sample d u 0 Y := by
  rw [sample_product d u 0 add]
  simp

lemma mul1 : sample d u 1 (X*Y) = sample d u 0 X * sample d u 1 Y +
    sample d u 1 X * sample d u 0 Y := by
  rw [sample_product d u 1 add]
  norm_num [sum_range_succ]

lemma mul2 : sample d u 2 (X*Y) = sample d u 0 X * sample d u 2 Y +
    sample d u 1 X * sample d u 1 Y + sample d u 2 X * sample d u 0 Y := by
  rw [sample_product d u 2 add]
  norm_num [sum_range_succ]
end

include row hv

theorem weight_sample (X : ι → Colour.Triple) :
    let f := fun i => sample (grade V tag) (character v hv) i (weight V P tag s X)
    f 0 = 1 ∧ f 1 = U V P tag v s 1 X ∧ f 2 = termTwo V P tag v s X := by
  have z : grade V tag 0 = 0 := by simp [grade]
  have h := action_zero V P tag v s row hv X
  dsimp only [weight]
  rw [High.exp_zero _ _ (grade_add V tag) z _ h,High.exp_one _ _ (grade_add V tag) z _ h,
    High.exp_two _ _ (grade_add V tag) z _ h,sample_action V P tag v s row hv,
    sample_action V P tag v s row hv]
  exact ⟨rfl,rfl,rfl⟩

theorem first_sample (q : Quiet V tag v) (i : Fin n) (X : ι → Colour.Triple) :
    sample (grade V tag) (character v hv) 2
      (weight V P tag s X * mark V P tag s i X) = firstTwo V P tag v s i X := by
  obtain ⟨a,b,c⟩ := weight_sample V P tag v s row hv X
  dsimp only at a b c
  rw [mul2 _ _ (grade_add V tag),a,b,c,one_mul]
  simp only [sample_mark V P tag v s row hv q]
  rfl

theorem both_sample (q : Quiet V tag v) (i k : Fin n) (X : ι → Colour.Triple) :
    sample (grade V tag) (character v hv) 2
      (weight V P tag s X * (mark V P tag s i X * mark V P tag s k X)) =
      bothTwo V P tag v s i k X := by
  obtain ⟨a,b,c⟩ := weight_sample V P tag v s row hv X
  dsimp only at a b c
  rw [mul2 _ _ (grade_add V tag),a,b,c,one_mul,mul2 _ _ (grade_add V tag),
    mul1 _ _ (grade_add V tag),mul0 _ _ (grade_add V tag)]
  simp only [sample_mark V P tag v s row hv q]
  rfl

#print axioms weight_sample
#print axioms both_sample
end YMCS.Curvature.Jet.Response
end
