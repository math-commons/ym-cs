import FlatPositive
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Torus.WilsonFlat
noncomputable section
variable {N : Shape} {U : Field N} {ι : Type} [Fintype ι] [DecidableEq ι]

def inject (s : Spin) (a : Index N) : State N := (a.1,a.2,s)

def corner (U : Field N) (s t : Spin) : Space N :=
  (dirac U + dirac U).submatrix (inject s) (inject t)

lemma entry (U : Field N) (s t : Spin) (a b : Index N) :
    corner U s t a b =
      (if s = t then even U a b else 0) + ∑ i, gamma i s t * odd U i a b := by
  rcases a with ⟨x,c⟩
  rcases b with ⟨y,d⟩
  simp only [corner,submatrix_apply,Matrix.add_apply,dirac,of_apply,inject,hop,even,
    Matrix.sub_apply,lap_eq,odd,star_eq_conjTranspose,conjTranspose_apply,
    T,one_apply,Prod.mk.injEq,Fin.sum_univ_three]
  by_cases e : s = t
  · subst t
    simp only [and_true,if_true]
    split <;> ring
  · simp only [e,and_false,if_false]
    ring

lemma north (U : Field N) : corner U 0 0 = A U := by
  ext a b
  rw [entry]
  simp [A,Fin.sum_univ_three,gamma]

lemma south (U : Field N) : corner U 1 1 = D U := by
  ext a b
  rw [entry]
  simp [D,Fin.sum_univ_three,gamma,sub_eq_add_neg]

lemma east (U : Field N) : corner U 0 1 = B U := by
  ext a b
  rw [entry]
  simp [B,Fin.sum_univ_three,gamma,sub_eq_add_neg]

lemma west (U : Field N) : corner U 1 0 = C U := by
  ext a b
  rw [entry]
  simp [C,Fin.sum_univ_three,gamma,sub_eq_add_neg]
end
end YMCS.Torus.WilsonFlat
