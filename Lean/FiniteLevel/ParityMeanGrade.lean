import JetNormalized
/-!
# Homogeneous pieces at a nonstationary background

Keep the ordinary high degree of every insertion. Derivatives of a
mark at a displaced center can already contribute in degree one.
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
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma order_sum (i k : α →₀ ℕ) :
    highOrder V (i+k) = highOrder V i + highOrder V k :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ => Nat.mul_add _)

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma order_vertex (hv : ∀ a, ‖v a‖ ≤ 1) (d : ℕ) (a : α) (X : ι → Colour.Triple) :
    sample (highOrder V) (character v hv) d ((label V).term (twice P s) X a) =
      if V.p a = d then v a * V.term (twice P s) X a else 0 := by
  have e : highOrder V (Finsupp.single a 1) = V.p a := by
    rw [highOrder,Finsupp.sum_single_index (by simp),mul_one]
  simp only [Input.term,label,map_smul,sample_atom,e,Occurrence.point]
  split_ifs <;> simp only [smul_zero,mul_smul_comm]
  all_goals rfl

include row hv

theorem order_part (i : Option (Fin n)) (d : ℕ) (X : ι → Colour.Triple) :
    sample (highOrder V) (character v hv) d (field V (twice P s) tag i X) =
      part V P tag v s i d X := by
  rw [← ((sample (highOrder V) (character v hv) d).hasSum (collected V _ tag row i X)).tsum_eq]
  apply tsum_congr
  intro a
  by_cases e : tag a = i <;> simp [letter,item,e,order_vertex V P v s hv]

theorem order_empty (i : Option (Fin n)) (X : ι → Colour.Triple) :
    sample (highOrder V) (character v hv) 0 (field V (twice P s) tag i X) = 0 := by
  rw [order_part V P tag v s row hv]
  apply tsum_zero_of
  exact fun a => if_neg (Nat.ne_of_gt (V.pos a))

theorem order_weight (X : ι → Colour.Triple) :
    let f := fun i => sample (highOrder V) (character v hv) i (weight V P tag s X)
    f 0 = 1 ∧ f 1 = U V P tag v s 1 X ∧ f 2 = termTwo V P tag v s X := by
  have z : highOrder V 0 = 0 := by simp [highOrder]
  have h := order_empty V P tag v s row hv none X
  dsimp only [weight]
  rw [High.exp_zero _ _ (order_sum V) z _ h,High.exp_one _ _ (order_sum V) z _ h,
    High.exp_two _ _ (order_sum V) z _ h,order_part V P tag v s row hv,
    order_part V P tag v s row hv]
  exact ⟨rfl,rfl,rfl⟩

#print axioms order_part
#print axioms order_weight
end YMCS.Curvature.Jet.Response
end
