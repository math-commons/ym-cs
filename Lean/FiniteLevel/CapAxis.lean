import CapStencil
/-!
# The diagonal terms in the squared Wilson operator cancel exactly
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

lemma lap_spin (U : Field N) (i j : Axis) :
    Commute (G N i) (laplace U j) := by
  rw [laplace_eq]
  exact ((Commute.one_right _).add_right (Commute.one_right _)).sub_right
    ((flight_comm U i j).add_right (flight_back U i j))

lemma own_skew (U : Field N) (i : Axis) :
    Commute (laplace U i) (skew U i) := by
  have h : Commute (flight U i) (star (flight U i)) :=
    (flight_unit U i).2.trans (flight_unit U i).1.symm
  rw [laplace_eq,skew]
  exact ((Commute.one_left _).add_left (Commute.one_left _)).sub_left
    (((Commute.refl _).sub_right h).add_left (h.symm.sub_right (Commute.refl _)))

lemma spin_square (U : Field N) (i : Axis) :
    laplace U i * laplace U i - clifford U i * clifford U i = (4:ℕ) • laplace U i := by
  rw [clifford,rearrange (skew_G U i i),G_sq,mul_one,laplace_eq,skew]
  have v := flight_unit U i
  generalize flight U i = T at *
  calc
    _ = (4:ℕ) • (1+1-(T+star T)) + (2:ℕ) • (T*star T+star T*T-(1+1)) := by
      noncomm_ring
    _ = _ := by rw [v.1,v.2,sub_self,smul_zero,add_zero]

lemma same_axis (U : Field N) (i : Axis) :
    star (part U i) * part U i =
      star (part U i) * (1+1) + (1+1) * part U i := by
  have e : Commute (laplace U i) (clifford U i) :=
    (own_skew U i).mul_right (lap_spin U i i).symm
  rw [part_star,part,sub_mul,mul_add,mul_add,e.eq]
  calc
    _ = laplace U i * laplace U i - clifford U i * clifford U i := by abel
    _ = _ := by rw [spin_square]; noncomm_ring

end LocalDet

#print axioms LocalDet.lap_spin
#print axioms LocalDet.own_skew
#print axioms LocalDet.spin_square
#print axioms LocalDet.same_axis

end FiveBox
end YMCS.Marked.FiniteLevel
