import SpinClifford
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

abbrev Order := Equiv.Perm Axis
abbrev Two := Matrix Spin Spin ℂ

def change (b : Bool) (A : Two) := if b then -A else A

lemma axis_swap (i j : Axis) (p : i ≠ j) :
    let S := gamma i - gamma j
    S * S = 2 ∧ ∀ k, S * gamma k = -(gamma (Equiv.swap i j k)) * S := by
  dsimp only
  constructor
  · rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,gamma_sq,gamma_sq,gamma_pair _ _ p]
    rw [show (2:Two) = 1 + 1 from (one_add_one_eq_two).symm]
    abel
  intro k
  by_cases x : k = i
  · subst k
    rw [Equiv.swap_apply_left,Matrix.sub_mul,neg_mul,Matrix.mul_sub,gamma_sq,gamma_sq]
    abel
  by_cases y : k = j
  · subst k
    rw [Equiv.swap_apply_right,Matrix.sub_mul,neg_mul,Matrix.mul_sub,gamma_sq,gamma_sq]
    abel
  rw [Equiv.swap_apply_of_ne_of_ne x y,Matrix.sub_mul,gamma_pair i k (Ne.symm x),
    gamma_pair j k (Ne.symm y),neg_mul,Matrix.mul_sub]
  abel

theorem cover (p : Order) :
    ∃ (S R : Two) (b : Bool), S * R = 1 ∧ ∀ i, S * gamma i = change b (gamma (p i)) * S := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,1,false,by simp,by simp [change]⟩
  | swap_mul p i j h ih =>
    obtain ⟨A,B,b,u,v⟩ := ih
    let S := gamma i - gamma j
    obtain ⟨x,y⟩ := axis_swap i j h
    refine ⟨S*A,B*((1/2:ℂ) • S),!b,?_,?_⟩
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc A,u,Matrix.one_mul,mul_smul_comm]
      have q : S * S = 1 + 1 := x.trans one_add_one_eq_two.symm
      rw [q,← two_smul ℂ (1 : Two),smul_smul]
      norm_num
    intro k
    rw [Matrix.mul_assoc,v,← Matrix.mul_assoc,Equiv.Perm.mul_apply]
    have t : S * gamma (p k) = -gamma (Equiv.swap i j (p k)) * S := y _
    cases b <;> simp [change,t,← Matrix.mul_assoc]

end Rigid

end
end YMCS.Torus
