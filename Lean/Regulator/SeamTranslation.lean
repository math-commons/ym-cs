import GaugeLattice
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NoncommRing

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

def move (i : Axis) (a : State N) : State N := (step a.1 i,a.2)

def trans (N : Shape) (i : Axis) : Kernel N := Matrix.of fun a b =>
  if move i a = b then seam a.1 i else 0

lemma move_injective (i : Axis) : Function.Injective (move (N := N) i) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have e := Prod.mk.inj h
  exact Prod.ext (add_right_cancel e.1) e.2

lemma sign_star (x : Site N) (i : Axis) : star (seam x i) = seam x i := by
  unfold seam
  split <;> simp

lemma sign_sq (x : Site N) (i : Axis) : seam x i * seam x i = 1 := by
  unfold seam
  split <;> simp

lemma sign_swap (x : Site N) {i j : Axis} (h : i ≠ j) :
    seam (step x i) j = seam x j := by simp [step,seam,h.symm]

lemma left (i : Axis) (T : Kernel N) (a b : State N) :
    (trans N i * T) a b = seam a.1 i * T (move i a) b := by
  simp [mul_apply,trans,ite_mul]

lemma right (i : Axis) (T : Kernel N) (a b : State N) :
    (T * star (trans N i)) a b = T a (move i b) * seam b.1 i := by
  simp only [star_eq_conjTranspose,mul_apply,trans,conjTranspose_apply,of_apply,apply_ite,
    star_zero,sign_star]
  simp

theorem trans_unitary (N : Shape) (i : Axis) : trans N i ∈ unitary (Kernel N) := by
  have h : trans N i * star (trans N i) = 1 := by
    ext a b
    rw [right,trans,of_apply,one_apply]
    simp only [(move_injective (N := N) i).eq_iff]
    split
    · subst b
      exact sign_sq _ _
    · simp
  exact ⟨mul_eq_one_comm.mp h,h⟩

theorem trans_comm (N : Shape) (i j : Axis) : Commute (trans N i) (trans N j) := by
  by_cases e : i = j
  · subst j; exact Commute.refl _
  show trans N i * trans N j = _
  ext a b
  rw [left,left]
  simp only [trans,of_apply,move,sign_swap _ e,sign_swap _ (Ne.symm e),steps _ i j]
  split <;> ring

end
end YMCS.Torus.WilsonFree
