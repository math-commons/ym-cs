import JetPinLocal
/-!
# A summable matrix bound without a volume factor

Sum over the second site inside the cost of the same letter.
The exponential in support cardinality pays for this count.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type}

variable (V : Input ι α Colour.Triple ℂ) (P : Parameters) (v : α → ℂ)
    (take : α → Prop)

open Filter Real
open scoped Topology
variable {D : ℕ} (degree : ∀ a, take a → D ≤ V.p a)
    (w : ι → ι → ℝ) (wn : ∀ i j, 0 ≤ w i j)
    (pay : ∀ a, ∀ i ∈ V.S a, ∀ j ∈ V.S a, ‖v a‖ * w i j ≤ 1)
    (i : ι) (b c : Axis) {r : ℝ} (hr : |r| ≤ 1)

variable [Fintype ι] [LinearOrder ι]
include degree wn pay hr

lemma letter_row (a : α) :
    (∑ j, ‖contrast V P v take (i,b) (j,c) r a‖ * w i j) ≤
      if i ∈ V.S a then exp (8*(V.S a).card)*V.charge P a * (2*(P.t/P.r)^D) else 0 := by
  have n := V.charge_nn P a
  have d := div_pos P.tp P.rp
  split
  · rename_i hi
    calc
      _ ≤ ∑ j, if j ∈ V.S a then 2*V.charge P a*(P.t/P.r)^D else 0 := by
        refine sum_le_sum fun j _ => ?_
        split
        · rename_i hj
          exact both_cost V P v take degree (wn i j) a (pay a i hi j hj) (i,b) (j,c) hr
        rename_i x
        have e : contrast V P v take (i,b) (j,c) r a = 0 := by
          by_contra h
          exact x (both_hit V P v take (i,b) (j,c) r a h).2
        rw [e,norm_zero,zero_mul]
      _ ≤ _ := by
        have g : ((V.S a).card:ℝ) ≤ exp (8*(V.S a).card) :=
          le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) (V.S a).card])
            (Real.add_one_le_exp (8*(V.S a).card))
        rw [← sum_filter,show univ.filter (fun j => j ∈ V.S a) = V.S a from by ext; simp,
          sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right g (show 0 ≤ 2*V.charge P a*(P.t/P.r)^D by
          positivity)).trans_eq (by ring)
  rename_i hi
  exact (sum_eq_zero (fun j _ => by
    have e : contrast V P v take (i,b) (j,c) r a = 0 := by
      by_contra h
      exact hi (both_hit V P v take (i,b) (j,c) r a h).1
    rw [e,norm_zero,zero_mul])).le

variable (row : Row V P)
include row

theorem pin_row {E : ι → ℂ}
    (h : ∀ j, HasSum (contrast V P v take (i,b) (j,c) r) (E j)) :
    (∑ j, |(E j).im| * w i j) ≤ 2*P.C*(P.t/P.r)^D := by
  have l : Tendsto (fun F : Finset α => ∑ j,
      ‖∑ a ∈ F, contrast V P v take (i,b) (j,c) r a‖ * w i j)
      atTop (𝓝 (∑ j, ‖E j‖ * w i j)) :=
    tendsto_finsetSum _ fun j _ => (h j).norm.mul_const _
  refine le_trans (sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (E j)) (wn i j))) ?_
  refine le_of_tendsto l (Eventually.of_forall fun F => ?_)
  refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (wn i j)) ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine (sum_le_sum fun a _ => letter_row V P v take degree w wn pay i b c hr a).trans ?_
  rw [← sum_filter,← sum_mul]
  have d := div_pos P.tp P.rp
  exact (mul_le_mul_of_nonneg_right (row F i) (show 0 ≤ 2*(P.t/P.r)^D by positivity)).trans_eq
    (by ring)

#print axioms pin_row
end YMCS.Curvature.Jet.Sparse
end
