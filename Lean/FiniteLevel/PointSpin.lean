import OrientedFaces
/-!
# Spin fibers for the Dirac matrix on a general winding lattice
The spatial shape is irrelevant in the Clifford calculation.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Lattice
open Matrix MeasureTheory Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexConjugate
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

open Rigid (Two kick)
abbrev Point (S : Type) := S × Color
abbrev Kernel (S : Type) := Matrix (State S) (State S) ℂ

def state (x : Point S) (s : Torus.Spin) : State S := (x.1,x.2,s)

def jump (d : Steps S) (U : Links S) (i : Axis) (x y : Point S) :=
  shift d 1 U i x.1 y.1 x.2 y.2

def fiber (d : Steps S) (U : Links S) (x y : Point S) : Two :=
  (if x = y then (2:ℂ) else 0) • (1:Two) -
    ∑ i, kick false i (jump d U i x y) (conj (jump d U i y x))

omit [Fintype S] in
lemma fiber_entry (d : Steps S) (U : Links S) (x y : Point S) (s t : Torus.Spin) :
    fiber d U x y s t = dirac d 1 U (state x s) (state y t) := by
  simp only [dirac,state,of_apply,fiber,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Prod.mk.injEq,Matrix.one_apply,← and_assoc]
  congr 1
  · rcases x with ⟨u,c⟩
    rcases y with ⟨v,b⟩
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  apply sum_congr rfl
  intro i _
  simp only [kick,Rigid.change,Bool.false_eq_true,if_false,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply,jump,hop,Complex.star_def,Matrix.sub_apply]
  ring

def lift (S : Type) [DecidableEq S] (A : Two) : Kernel S := Matrix.of fun a b =>
  if a.1 = b.1 ∧ a.2.1 = b.2.1 then A a.2.2 b.2.2 else 0

lemma lift_mul (S : Type) [Fintype S] [DecidableEq S] (A B : Two) :
    lift S A * lift S B = lift S (A * B) := by
  ext ⟨x,c,s⟩ ⟨y,b,t⟩
  by_cases h : x = y ∧ c = b
  · obtain ⟨rfl,rfl⟩ := h
    simp [lift,mul_apply,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite]
  simp [lift,mul_apply,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite]

lemma lift_one (S : Type) [DecidableEq S] : lift S 1 = 1 := by
  ext ⟨x,c,s⟩ ⟨y,b,t⟩
  simp [lift,one_apply,ite_and]

lemma lift_left (D : Kernel S) (A : Two) (x y : Point S) (s t : Torus.Spin) :
    (lift S A * D) (state x s) (state y t) =
      ∑ k, A s k * D (state x k) (state y t) := by
  simp [lift,state,mul_apply,Fintype.sum_prod_type,ite_and,ite_mul]

lemma lift_right (D : Kernel S) (A : Two) (x y : Point S) (s t : Torus.Spin) :
    (D * lift S A) (state x s) (state y t) =
      ∑ k, D (state x s) (state y k) * A k t := by
  simp [lift,state,mul_apply,Fintype.sum_prod_type,ite_and,mul_ite]

end Lattice

#print axioms Lattice.fiber_entry
#print axioms Lattice.lift_mul
#print axioms Lattice.lift_one
#print axioms Lattice.lift_left
#print axioms Lattice.lift_right

end FiveBox
end YMCS.Marked.FiniteLevel
