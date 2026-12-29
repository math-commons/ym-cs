import CellTurn
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle

variable {n : ℕ}

variable [DecidableEq S]
def move (δ : S → S) (z : S → ℂ) (u : S → SU) : Mat (Color × S) :=
  Matrix.of fun i j => if δ i.2 = j.2 then z i.2 * (u i.2).val i.1 j.1 else 0

omit [Fintype S] in
lemma move_continuous (δ : S → S) (z : S → ℂ) : Continuous (move δ z) := by
  apply continuous_matrix
  rintro ⟨i,x⟩ ⟨j,y⟩
  simp only [move,of_apply]
  split
  · exact continuous_const.mul ((continuous_apply x).subtype_val.matrix_elem _ _)
  exact continuous_const

lemma move_unitary (δ : S → S) (z : S → ℂ) (u : S → SU)
    (d : Function.Injective δ) (r : ∀ x, z x * conj (z x) = 1) :
    (move δ z u)ᴴ * move δ z u = 1 := by
  apply mul_eq_one_comm.mpr
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [mul_apply,Fintype.sum_prod_type]
  by_cases e : x = y
  · subst y
    have a := congrArg (fun M : Mat Color => M i j) (colour_data (u x)).2.2
    simp only [mul_apply,conjTranspose_apply,Complex.star_def] at a
    simp only [move,of_apply,conjTranspose_apply,ite_mul,zero_mul,sum_ite_eq,
      mem_univ,if_true,Complex.star_def,Matrix.one_apply,Prod.mk.injEq,and_true]
    simp only [Matrix.one_apply] at a
    rw [← a]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_mul, mul_mul_mul_comm,r,one_mul]
  · have w := d.ne e
    simp [move,one_apply,e,ite_mul,Ne.symm w]

end Bridge

end
end YMCS.Torus
