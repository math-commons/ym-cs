import ProbeBudget
/-!
# A concrete polynomial choice of all three integer parameters
Each rank ceiling fixes its probe scale before mesh refinement.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

@[irreducible] def qAt (r : ℕ) := 2^144 * (r+1)^13
@[irreducible] def nAt (r : ℕ) := 2^18 * (r+1)^3 * qAt r ^ 2
@[irreducible] def pAt (r : ℕ) := 2^16 * (r+1)^4 * nAt r ^ 3

variable {d r : ℕ}

lemma q_cast (r : ℕ) : (qAt r:ℝ) = 2^144 * ((r:ℝ)+1)^13 := by
  unfold qAt
  norm_num

lemma n_cast (r : ℕ) : (nAt r:ℝ) = 2^18 * ((r:ℝ)+1)^3 * (qAt r:ℝ)^2 := by
  unfold nAt
  norm_num

lemma p_cast (r : ℕ) : (pAt r:ℝ) = 2^16 * ((r:ℝ)+1)^4 * (nAt r:ℝ)^3 := by
  unfold pAt
  norm_num

lemma q_pos (r : ℕ) : 0 < qAt r := by unfold qAt; positivity
lemma n_pos (r : ℕ) : 0 < nAt r := by have := q_pos r; unfold nAt; positivity
lemma p_pos (r : ℕ) : 0 < pAt r := by have := n_pos r; unfold pAt; positivity

theorem choices (a : d ≤ r) :
    Dials d ((r:ℝ)+1) (pAt r) (qAt r) (nAt r) := by
  have u := q_pos r
  have v := n_pos r
  have w := p_pos r
  have z : 1 ≤ (r:ℝ)+1 := by simp
  have t : (d:ℝ)+1 ≤ (r:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right a 1
  refine ⟨⟨t,?_⟩,⟨t,?_⟩,?_,?_,?_⟩
  · rw [p_cast]
    have n : 1 ≤ (nAt r:ℝ) := by exact_mod_cast v
    exact (mul_le_mul (by norm_num : (64:ℝ) ≤ 2^16)
      (pow_le_pow_right₀ z (by decide : 2 ≤ 4)) (by positivity) (by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ n))
  · rw [q_cast]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ z (by decide)) (by positivity) (by norm_num)
  · unfold nAt
    exact ((by decide : 16 ≤ (2:ℕ)^18).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  · unfold price
    rw [div_le_div_iff₀ (by positivity) (by positivity),p_cast]
    norm_num
  unfold allowance
  rw [div_le_div_iff₀ (by positivity) (by positivity),n_cast]
  linarith only [show 0 ≤ ((r:ℝ)+1)^3 * (qAt r:ℝ)^2 by positivity]

theorem exact_price (r : ℕ) : price ((r:ℝ)+1) (qAt r) = tolerance r / 256 := by
  unfold price tolerance
  rw [q_cast]
  have z : 0 < (r:ℝ)+1 := by positivity
  field_simp
  ring

end SingleCut

#print axioms SingleCut.q_pos
#print axioms SingleCut.n_pos
#print axioms SingleCut.p_pos
#print axioms SingleCut.choices
#print axioms SingleCut.exact_price

end FiveBox
end YMCS.Marked.FiniteLevel
