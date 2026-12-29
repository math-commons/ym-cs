import LoopStepWindingNoise
/-!
# Sum of harmonic corrections for two prescriptions with the same winding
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

namespace Winding
variable {X : Type} [Fintype X] {A B H : X → ℝ} {C : ℝ}

def adjust (A H : X → ℝ) := (∑ i, (A i-H i)^2) - ∑ i, A i ^ 2

lemma adjust_diff (a : ∀ i, |H i| ≤ C) :
    |adjust A H-adjust B H| ≤ 2*C*∑ i, |A i-B i| := by
  unfold adjust
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [show (A i-H i)^2 - A i^2 - ((B i-H i)^2 - B i^2) =
        -(2*H i*(A i-B i)) by ring, abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num: (0:ℝ)<2)]
  gcongr
  exact a i

variable {Y : ℕ → Type} [∀ j, Fintype (Y j)] {S : Finset ℕ} {m : ℝ}

theorem budget {A B H : ∀ j, Y j → ℝ} {p q w : ℕ → ℝ}
    (a : ∀ j ∈ S, ∀ i, |H j i| ≤ p j)
    (b : ∀ j ∈ S, ∑ i, |A j i - B j i| ≤ q j)
    (e : ∀ j ∈ S, p j * q j ≤ w j / m)
    (h : ∀ j ∈ S, 0 ≤ p j) :
    |(∑ j ∈ S, adjust (A j) (H j)) - ∑ j ∈ S, adjust (B j) (H j)| ≤
      2*(∑ j ∈ S, w j)/m := by
  rw [← sum_sub_distrib,mul_sum,Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have c := mul_le_mul_of_nonneg_left (b j hj) (h j hj)
  refine (adjust_diff (a j hj)).trans ?_
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (c.trans (e j hj)) (by norm_num)

end Winding

end Step

#print axioms Step.Winding.adjust_diff
#print axioms Step.Winding.budget

end YMCS.Torus.WilsonLoop.Time
