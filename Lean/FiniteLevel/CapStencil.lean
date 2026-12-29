import CapSwap
/-!
# Covariant decomposition of the full Wilson operator and the one-axis identity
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

def grad (U : Field N) (i : Axis) := 1 - flight U i
def laplace (U : Field N) (i : Axis) := star (grad U i) * grad U i
def skew (U : Field N) (i : Axis) := flight U i - star (flight U i)
def clifford (U : Field N) (i : Axis) := skew U i * G N i
def part (U : Field N) (i : Axis) := laplace U i + clifford U i

lemma skew_G (U : Field N) (i j : Axis) : Commute (G N i) (skew U j) :=
  (flight_comm U i j).sub_right (flight_back U i j)

lemma spin_unit (N : Shape) (i : Axis) : G N i ∈ unitary (Kernel N) :=
  ⟨by rw [G_star,G_sq],by rw [G_star,G_sq]⟩

lemma laplace_eq (U : Field N) (i : Axis) :
    laplace U i = 1+1 - (flight U i + star (flight U i)) := by
  rw [laplace,grad,star_sub,star_one,sub_mul,mul_sub,mul_sub,(flight_unit U i).1]
  noncomm_ring

lemma laplace_star (U : Field N) (i : Axis) : star (laplace U i) = laplace U i := by
  rw [laplace,star_mul,star_star]

lemma clifford_star (U : Field N) (i : Axis) : star (clifford U i) = -clifford U i := by
  have h : star (skew U i) = -skew U i := by rw [skew,star_sub,star_star,neg_sub]
  rw [clifford,star_mul,G_star,h,mul_neg,(skew_G U i i).eq]

lemma part_star (U : Field N) (i : Axis) :
    star (part U i) = laplace U i - clifford U i := by
  rw [part,star_add,laplace_star,clifford_star,sub_eq_add_neg]

lemma part_twice (U : Field N) (i : Axis) :
    part U i = 1 + 1 - (kernel U i + kernel U i) := by
  rw [part,laplace_eq,clifford,skew,sub_mul,hop_choice,choose_double]
  abel

lemma full_stencil (U : Field N) :
    dirac U + dirac U = part U 0 + part U 1 + part U 2 - (1+1) := by
  rw [WilsonFree.twice,Fin.sum_univ_three,part_twice,part_twice,part_twice]
  abel

end LocalDet

#print axioms LocalDet.skew_G
#print axioms LocalDet.spin_unit
#print axioms LocalDet.laplace_eq
#print axioms LocalDet.laplace_star
#print axioms LocalDet.clifford_star
#print axioms LocalDet.part_star
#print axioms LocalDet.part_twice
#print axioms LocalDet.full_stencil

end FiveBox
end YMCS.Marked.FiniteLevel
