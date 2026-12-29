import CapCosts
/-!
# Counting the five error terms for each unordered pair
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

def bothWays (U : Field N) (i j : Axis) :=
  star (part U i) * part U j + star (part U j) * part U i

def defectOp (U : Field N) (i j : Axis) :=
  bothWays U i j - (positive U i j + positive U j i)

def switchOp (U : Field N) (i j : Axis) :=
  laplace U i * clifford U j - clifford U j * laplace U i

lemma split_pair (U : Field N) (i j : Axis) :
    defectOp U i j =
      ((laplace U i * laplace U j - positive U i j) +
        (laplace U j * laplace U i - positive U j i)) +
      (switchOp U i j + switchOp U j i) -
      (clifford U i * clifford U j + clifford U j * clifford U i) := by
  rw [defectOp,bothWays,part_star,part_star,part,part,switchOp,switchOp]
  simp only [sub_mul,mul_add]
  abel

theorem pair_cost (h : Cap ε U) (i j : Axis) (u : i ≠ j) :
    ‖defectOp U i j‖ ≤ 20*ε := by
  have s (a b : Axis) : ‖switchOp U a b‖ ≤ 4*ε := spin_swap h a b
  rw [split_pair]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (mixed_cost h i j) (mixed_cost h j i)))
      ((norm_add_le _ _).trans (add_le_add (s i j) (s j i))))) (anti_cost h i j u)).trans ?_)
  exact le_of_eq (by ring)

lemma total_square (U : Field N) :
    star (dirac U + dirac U) * (dirac U + dirac U) =
      (4:ℕ) • (1:Kernel N) + bothWays U 0 1 + bothWays U 0 2 + bothWays U 1 2 := by
  rw [full_stencil,star_sub,star_add,star_add,star_add,star_one]
  simp only [sub_mul,mul_sub,add_mul,mul_add,bothWays,same_axis,one_mul,mul_one]
  rw [show (4:ℕ) = 2+2 by decide,add_smul,two_smul]
  abel

end LocalDet

#print axioms LocalDet.split_pair
#print axioms LocalDet.pair_cost
#print axioms LocalDet.total_square

end FiveBox
end YMCS.Marked.FiniteLevel
