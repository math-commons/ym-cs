import PinBox
/-!
# A local ratio target with no cost for the probability of the wall
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable (l : ℕ)

def wins (l n m j : ℕ) (b : ℝ) :=
  ∃ x : Links (spatial n m j),
    b * CapSignal.part (regularGrid m) l n 1 j * shortWall n m j l x < longWall n m j l x

lemma from_win {b : ℝ} (p : 0 < b) (v : wins l n m j b) :
    b^2 * CapSignal.part (regularGrid m) l n 1 j ^ 2 < CapSignal.part (regularGrid m) l n 2 j := by
  obtain ⟨I,f,d,c,H,a,_⟩ := unpaired (filled (Row (spatial n m j))) l
  obtain ⟨x,t⟩ := v
  rw [short_diag n m j a,long_diag n m j a,first_reading n m j a] at t
  rw [first_reading n m j a,second_reading n m j a]
  exact Kernel.from_pin _ p (half_symm n m j a) t

lemma find_win {b : ℝ} (q :
    b * CapSignal.part (regularGrid m) l n 1 j ^ 2 < CapSignal.part (regularGrid m) l n 2 j) :
    wins l n m j b := by
  obtain ⟨I,f,d,c,H,a,_⟩ := unpaired (filled (Row (spatial n m j))) l
  rw [first_reading n m j a,second_reading n m j a] at q
  obtain ⟨x,v⟩ := (half n m j a).integrated_floor (μ:=sides (spatial n m j)) b q
  refine ⟨x,?_⟩
  rw [short_diag n m j a,long_diag n m j a,first_reading n m j a]
  exact v

theorem win_bound {b C : ℝ} (p : 0 < b) (q : 1 ≤ C*b^2) (v : wins l n m j b) :
    pairBound l n m j C := by
  have u := from_win n m j l p v
  have w : 0 ≤ C := nonneg_of_mul_nonneg_left (zero_le_one.trans q) (by positivity)
  unfold pairBound
  have a := mul_le_mul_of_nonneg_right q (sq_nonneg (CapSignal.part (regularGrid m) l n 1 j))
  rw [one_mul,mul_assoc] at a
  exact a.trans (mul_le_mul_of_nonneg_left u.le w)

theorem bound_win {C : ℝ} (v : pairBound l n m j C)
    (p : 0 < CapSignal.part (regularGrid m) l n 2 j) :
    wins l n m j (1/(|C|+1)) := by
  apply find_win
  rw [one_div,inv_mul_lt_iff₀ (by positivity)]
  exact lt_of_le_of_lt v (mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (le_abs_self C) (lt_add_one _)) p)

#print axioms from_win
#print axioms find_win
#print axioms win_bound
#print axioms bound_win

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
