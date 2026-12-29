import LoopStepSharing
/-!
# Exponential kernel derivative sums cost the squared occupancy divided by the coupling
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

namespace Step
open Reference Vacuum.Forest

namespace Fan

lemma price {β a C : ℝ} {d : ℕ} (p : 0 < β) (q : 0 ≤ a) (h : (d:ℝ) ≤ C * β) :
    (1+a/β)^d - 1 ≤ (a * Real.exp (C*a) / β) * d := by
  let u := (d:ℝ)*(a/β)
  have v : 0 ≤ u := by unfold u; positivity
  have b : u ≤ C*a := by
    calc
      _ ≤ C * β * (a/β) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  have t : (1+a/β)^d ≤ Real.exp u := by
    unfold u
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [add_comm]
    exact Real.add_one_le_exp _
  have x := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at x
  calc
    _ ≤ Real.exp u - 1 := sub_le_sub t le_rfl
    _ ≤ u * Real.exp u := by linarith only [x]
    _ ≤ u * Real.exp (C*a) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) v
    _ = _ := by unfold u; ring

end Fan

namespace Fan
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq L]

theorem kernel_cost {w : P → ℝ} (v : ∀ p, 0 ≤ w p) (links : P → Finset L)
    {β a C : ℝ} (p : 0 < β) (q : 0 ≤ a) (h : ∀ x, ((links x).card:ℝ) ≤ C * β) :
    ∑ i, ∑ j, w i * w j * ((1+a/β)^(links i ∩ links j).card - 1) ≤
      (a * Real.exp (C*a)/β) * ∑ e, occupancy w links e ^ 2 := by
  rw [← overlap w links]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  have b : ((links i ∩ links j).card:ℝ) ≤ C * β :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans (h i)
  rw [mul_left_comm (a * Real.exp (C*a)/β) (w i * w j)]
  exact mul_le_mul_of_nonneg_left (price p q b) (mul_nonneg (v i) (v j))

end Fan

end Step

#print axioms Step.Fan.price
#print axioms Step.Fan.kernel_cost

end YMCS.Torus.WilsonLoop.Time
