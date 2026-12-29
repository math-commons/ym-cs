import OrientedValue
/-!
# Concrete proper frames
For exchange of the time and translated axes reverse the spectator.
For the spectator cut use a cyclic change with no reversal.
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

open Rigid (Two)
open WilsonFree

def straight : Rigid.Order := Equiv.refl _
def exchange : Rigid.Order := Equiv.swap 0 2
def spectator : Rigid.Order := exchange.trans (Equiv.swap 0 1)
def none : Axis → Bool := fun _ => false
def reflected (i : Axis) := decide (i = 1)

lemma proper_straight : Proper straight none := by
  refine ⟨by simp [none],1,1,one_mul _,?_⟩
  intro i
  simp [none,straight,Rigid.change]

def diff (i j : Axis) := gamma i - gamma j

lemma inv_diff (i j : Axis) (v : i ≠ j) :
    diff i j * ((1/2:ℂ) • diff i j) = 1 := by
  have e : diff i j * diff i j = 1 + 1 :=
    (Rigid.axis_swap i j v).1.trans one_add_one_eq_two.symm
  rw [mul_smul_comm,e,← two_smul ℂ (1 : Two),smul_smul]
  norm_num

lemma proper_exchange : Proper exchange reflected := by
  refine ⟨by simp [reflected],
    gamma 1 * diff 0 2,((1/2:ℂ) • diff 0 2) * gamma 1,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (diff _ _),inv_diff _ _ (by decide),Matrix.one_mul,
      gamma_sq]
  intro i
  have e : diff 0 2 * gamma i = -gamma (exchange i) * diff 0 2 :=
    (Rigid.axis_swap 0 2 (by decide)).2 i
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,← Matrix.mul_assoc _ (gamma 1)]
  have r : gamma 1 * -gamma (exchange i) =
      Rigid.change (reflected i) (gamma (exchange i)) * gamma 1 := by
    by_cases b : i = 1
    · subst i
      simp [reflected,show exchange 1 = 1 by decide,Rigid.change]
    have g : (1:Axis) ≠ exchange i := by
      intro q
      exact b (exchange.injective (q.symm.trans (show (1:Axis) = exchange 1 by decide)))
    simp [reflected,b,Rigid.change,gamma_pair _ _ g]
  rw [r]

lemma proper_spectator : Proper spectator none := by
  refine ⟨by simp [none],diff 0 1 * diff 0 2,
    ((1/2:ℂ) • diff 0 2) * ((1/2:ℂ) • diff 0 1),?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (diff 0 2),inv_diff _ _ (by decide),
      Matrix.one_mul,inv_diff _ _ (by decide)]
  intro i
  have e : diff 0 2 * gamma i = -gamma (exchange i) * diff 0 2 :=
    (Rigid.axis_swap 0 2 (by decide)).2 i
  have f : diff 0 1 * gamma (exchange i) = -gamma (spectator i) * diff 0 1 :=
    (Rigid.axis_swap 0 1 (by decide)).2 (exchange i)
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,mul_neg,f,neg_mul,neg_mul,neg_mul,neg_neg,Matrix.mul_assoc]
  rfl

end Lattice

#print axioms Lattice.proper_straight
#print axioms Lattice.inv_diff
#print axioms Lattice.proper_exchange
#print axioms Lattice.proper_spectator

end FiveBox
end YMCS.Marked.FiniteLevel
