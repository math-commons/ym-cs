import PointSpin
/-!
# Spin transport through a reversed spectator
A reversed hop exchanges the forward and backward terms, exactly
compensating the sign of the corresponding Clifford generator.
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
variable {d : Steps S} {D : Steps T} {p : Rigid.Order} {v : Axis → Bool}

namespace Change
variable (a : Change d D p v)

open Rigid (Two kick)

def points : Point S ≃ Point T := a.site.prodCongr (Equiv.refl _)
def states : State S ≃ State T := a.site.prodCongr (Equiv.refl _)

section
omit [Fintype S] [Fintype T]

lemma jump_forward (U : Links T) (x y : Point S) (i : Axis) (e : v i = false) :
    jump d (a.field U) i x y = jump D U (p i) (a.points x) (a.points y) := by
  simp [jump,shift,points,a.forward _ _ e,a.advance _ _ e]

lemma jump_reverse (U : Links T) (x y : Point S) (i : Axis) (e : v i = true) :
    jump d (a.field U) i x y = conj (jump D U (p i) (a.points y) (a.points x)) := by
  have b : D (a.site y.1) (p i) = a.site x.1 ↔ d x.1 i = y.1 := by
    obtain ⟨s,h⟩ := (a.bijective i e).2 y.1
    change d s i = y.1 at h
    rw [← h,a.back _ _ e,a.site.injective.eq_iff]
    exact eq_comm.trans (a.bijective i e).1.eq_iff.symm
  obtain ⟨x,c⟩ := x
  obtain ⟨y,k⟩ := y
  dsimp only at b
  simp only [jump,shift,points,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    Pi.one_apply,one_mul,b,a.reverse _ _ e]
  split
  · next z =>
    rw [z]
    rfl
  simp

variable {A : Two}

omit [DecidableEq S] [DecidableEq T] in
lemma one_spin (i : Axis) (h : A * gamma i = Rigid.change (v i) (gamma (p i)) * A)
    (x y : ℂ) :
    A * kick false i x y = kick (v i) (p i) x y * A := by
  have e : Rigid.change false (gamma i) = gamma i := rfl
  simp only [kick,e,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,h]

lemma kick_spin (h : ∀ i, A * gamma i = Rigid.change (v i) (gamma (p i)) * A)
    (U : Links T) (x y : Point S) (i : Axis) :
    A * kick false i (jump d (a.field U) i x y) (conj (jump d (a.field U) i y x)) =
    kick false (p i) (jump D U (p i) (a.points x) (a.points y))
      (conj (jump D U (p i) (a.points y) (a.points x))) * A := by
  rw [one_spin i (h i)]
  cases b : v i
  · rw [a.jump_forward _ _ _ _ b,a.jump_forward _ _ _ _ b]
  rw [a.jump_reverse _ _ _ _ b,a.jump_reverse _ _ _ _ b]
  have k (i : Axis) (z w : ℂ) : kick true i z (conj (conj w)) = kick false i w z := by
    simp [kick,Rigid.change,sub_eq_add_neg,add_comm]
  rw [k]

theorem intertwines (h : ∀ i, A * gamma i = Rigid.change (v i) (gamma (p i)) * A)
    (U : Links T) (x y : Point S) :
    A * fiber d (a.field U) x y = fiber D U (a.points x) (a.points y) * A := by
  rw [fiber,fiber,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Equiv.apply_eq_iff_eq,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul]
  congr 1
  exact Fintype.sum_equiv p _ _ fun i => a.kick_spin h U x y i

end
end Change
end Lattice

#print axioms Lattice.Change.jump_forward
#print axioms Lattice.Change.jump_reverse
#print axioms Lattice.Change.one_spin
#print axioms Lattice.Change.kick_spin
#print axioms Lattice.Change.intertwines

end FiveBox
end YMCS.Marked.FiniteLevel
