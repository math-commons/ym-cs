import CapAxis
/-!
# Each mixed term has an error of at most four plaquette norms
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

lemma lap_swap (h : Cap ε U) (i j : Axis) :
    Swap (laplace U i) (flight U j) (2*ε) := by
  rw [laplace_eq]
  exact (Swap.twin (flight_difference h i j) (flight_unit U i)).2

lemma spin_swap (h : Cap ε U) (i j : Axis) :
    Swap (laplace U i) (clifford U j) (4*ε) := by
  have t : Swap (laplace U i) (skew U j) (4*ε) := by
    rw [show 4*ε = 2*(2*ε) by ring]
    exact ((Swap.twin (lap_swap h i j).flip (flight_unit U j)).1).flip
  have e : laplace U i * clifford U j - clifford U j * laplace U i =
      (laplace U i * skew U j - skew U j * laplace U i) * G N j := by
    rw [clifford,sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
      (lap_spin U j i).eq]
  unfold Swap
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  rw [CStarRing.norm_of_mem_unitary (spin_unit _ _),mul_one]
  exact t

lemma anti_cost (h : Cap ε U) (i j : Axis) (u : i ≠ j) :
    ‖clifford U i * clifford U j + clifford U j * clifford U i‖ ≤ 4*ε := by
  have a : Swap (skew U i) (flight U j) (2*ε) :=
    (Swap.twin (flight_difference h i j) (flight_unit U i)).1
  have t : Swap (skew U i) (skew U j) (4*ε) := by
    rw [show 4*ε = 2*(2*ε) by ring]
    exact ((a.flip.twin (flight_unit U j)).1).flip
  rw [clifford,clifford,rearrange (skew_G U i j),rearrange (skew_G U j i),
    G_pair N j i (Ne.symm u),mul_neg,← sub_eq_add_neg,← sub_mul]
  refine (norm_mul_le _ _).trans ?_
  rw [CStarRing.norm_of_mem_unitary ((unitary _).mul_mem (spin_unit N i) (spin_unit N j)),
    mul_one]
  exact t

def positive (U : Field N) (i j : Axis) :=
  star (grad U i * grad U j) * (grad U i * grad U j)

lemma mixed_cost (h : Cap ε U) (i j : Axis) :
    ‖laplace U i * laplace U j - positive U i j‖ ≤ 4*ε := by
  have a : Swap (laplace U i) (star (grad U j)) (2*ε) := by
    rw [grad,star_sub,star_one]
    exact ((lap_swap h i j).flip.unit (flight_unit U j)).negate.flip
  have b : ‖grad U j‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,CStarRing.norm_of_mem_unitary (flight_unit U j)]
    norm_num
  have e : laplace U i * laplace U j - positive U i j =
      (laplace U i * star (grad U j) - star (grad U j) * laplace U i) * grad U j := by
    simp only [positive,laplace,star_mul,sub_mul,Matrix.mul_assoc]
  rw [e]
  refine (norm_mul_le _ _).trans ((mul_le_mul a b (norm_nonneg _)
    (mul_nonneg (by norm_num) h.1)).trans ?_)
  exact le_of_eq (by ring)

end LocalDet

#print axioms LocalDet.lap_swap
#print axioms LocalDet.spin_swap
#print axioms LocalDet.anti_cost
#print axioms LocalDet.mixed_cost

end FiveBox
end YMCS.Marked.FiniteLevel
