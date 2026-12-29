import WeaveCover
/-!
# Account for arbitrary spin insertions at their actual operator norms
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


variable {T : Mat I} {s : ℕ}

lemma flatten (V : Mat I) :
    ∃ U : Mat I, ‖U‖ ≤ 1 ∧ V = ‖V‖ • U := by
  by_cases h : V = 0
  · exact ⟨0,by simp,by simp [h]⟩
  have d := norm_pos_iff.mpr h
  refine ⟨‖V‖⁻¹ • V,?_,(smul_inv_smul₀ d.ne' V).symm⟩
  rw [norm_smul,norm_inv,Real.norm_of_nonneg d.le,inv_mul_cancel₀ d.ne']

lemma one_letter (L R : Mat I) (a : Covers T A) :
    ∃ C : Mat I, Run (Covers T) 1 2 C ∧ L * A * R = (‖L‖ * ‖R‖) • C := by
  obtain ⟨U,u,h⟩ := flatten L
  obtain ⟨V,v,e⟩ := flatten R
  refine ⟨_,((Run.unit u).join (.single a)).join (.unit v),?_⟩
  conv_lhs => rw [h,e]
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]

lemma factors (L R F : Fin n → Mat I) (a : ∀ i, Covers T (F i)) :
    ∃ C : Mat I, Run (Covers T) n (2*n) C ∧ rprod (fun i => L i * F i * R i) =
      (∏ i, ‖L i‖ * ‖R i‖) • C := by
  induction n with
  | zero => exact ⟨1,.empty,by simp [rprod_zero]⟩
  | succ n ih =>
    obtain ⟨X,x,h⟩ := ih (fun i => L i.succ) (fun i => R i.succ)
      (fun i => F i.succ) (fun i => a i.succ)
    obtain ⟨Y,y,e⟩ := one_letter (L 0) (R 0) (a 0)
    rw [Nat.mul_succ]
    refine ⟨_,x.join y,?_⟩
    rw [rprod_cons,h,e,Fin.prod_univ_succ,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

#print axioms flatten
#print axioms one_letter
#print axioms factors

end Interlace
end YMCS.Torus.WilsonLoop.Time
