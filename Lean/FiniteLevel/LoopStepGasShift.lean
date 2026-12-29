import LoopStepStopCompact
/-!
# Commuting insertion operators on disjoint occupied matrix slots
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

namespace Gas
abbrev Reading (E V : Type) := Finset E → (E → V) → ℂ

structure Piece (E V κ : Type) where
  slots : Finset E
  some : slots.Nonempty
  paint : κ → E → V
  coef : κ → ℂ
  scalar : ℂ

namespace Piece
variable {E V κ : Type} [Fintype κ]

def put (A : Piece E V κ) (b : κ) (v : E → V) (i : E) :=
  if i ∈ A.slots then A.paint b i else v i

def act (A : Piece E V κ) (f : Reading E V) : Reading E V :=
  fun B v => if Disjoint B A.slots then
     ∑ b, A.coef b * f (B ∪ A.slots) (A.put b v) else 0

theorem act_zero (A : Piece E V κ) (f : Reading E V) (B : Finset E) (v : E → V)
    (h : ¬Disjoint B A.slots) : A.act f B v = 0 := by
  simp [act,h]

theorem act_add (A : Piece E V κ) (f g : Reading E V) :
    A.act (f+g) = A.act f + A.act g := by
  funext B v
  simp only [act,Pi.add_apply]
  split
  · simp only [mul_add,sum_add_distrib]
  · simp

theorem act_sub (A : Piece E V κ) (f g : Reading E V) :
    A.act (f-g) = A.act f - A.act g := by
  funext B v
  simp only [act,Pi.sub_apply]
  split
  · simp only [mul_sub,sum_sub_distrib]
  · simp

theorem act_smul (A : Piece E V κ) (f : Reading E V) (z : ℂ) :
    A.act (z • f) = z • A.act f := by
  funext B v
  simp only [act,Pi.smul_apply,smul_eq_mul]
  split
  · simp only [mul_sum,mul_left_comm z]
  · simp

theorem act_sum (A : Piece E V κ) {ι : Type} (f : ι → Reading E V) (s : Finset ι) :
    A.act (∑ i ∈ s, f i) = ∑ i ∈ s, A.act (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    funext B v
    simp [act]
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h,act_add,ih]

theorem act_nil (A : Piece E V κ) (f : Reading E V) :
    A.act (A.act f) = 0 := by
  funext B v
  have x : ¬Disjoint (B ∪ A.slots) A.slots := by
    obtain ⟨i,h⟩ := A.some
    exact fun e => disjoint_left.mp e (mem_union_right _ h) h
  simp [act,x]

omit [Fintype κ] in
theorem put_comm (A D : Piece E V κ) (h : Disjoint A.slots D.slots)
    (a b : κ) (v : E → V) :
    A.put a (D.put b v) = D.put b (A.put a v) := by
  funext i
  by_cases x : i ∈ A.slots
  · have n : i ∉ D.slots := disjoint_left.mp h x
    simp [put,x,n]
  simp [put,x]

theorem act_comm (A D : Piece E V κ) (f : Reading E V) :
    A.act (D.act f) = D.act (A.act f) := by
  funext B v
  simp only [act,disjoint_union_left]
  by_cases x : Disjoint B A.slots
  · by_cases y : Disjoint B D.slots
    · by_cases z : Disjoint A.slots D.slots
      · simp only [x,y,z,z.symm,and_self,if_true,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro a _
        rw [put_comm A D z,union_right_comm,mul_left_comm]
      have n : ¬Disjoint D.slots A.slots := fun h => z h.symm
      simp [x,y,z,n]
    simp [x,y]
  simp [x]

end Piece
end Gas

end Step

#print axioms Step.Gas.Piece.act_add
#print axioms Step.Gas.Piece.act_sub
#print axioms Step.Gas.Piece.act_smul
#print axioms Step.Gas.Piece.act_sum
#print axioms Step.Gas.Piece.act_nil
#print axioms Step.Gas.Piece.put_comm
#print axioms Step.Gas.Piece.act_comm

end YMCS.Torus.WilsonLoop.Time
