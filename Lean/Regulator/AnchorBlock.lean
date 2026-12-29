import LayerAnchor
import RetainedCompression
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {k : Axis} (U : Field (fine l M))


def inc (l : ℕ+) (M : Shape) : Matrix (State (fine l M)) (State M) ℂ :=
  Matrix.of fun a b => if a = anchor l b then 1 else 0

def takeBlock (l : ℕ+) (M : Shape) (A : Kernel (fine l M)) :=
  A.submatrix (anchor l) (anchor l)

lemma image_eq (l : ℕ+) (M : Shape) :
    inc l M * (inc l M)ᵀ = hinges l M := by
  rw [hinges_eq]
  ext a b
  rw [mul_apply]
  by_cases h : alignedSite l M a.1
  · have e : anchor l (lowerState l M a) = a := by simp [anchor,lowerState,if_aligned h]
    rw [sum_eq_single_of_mem (lowerState l M a) (mem_univ _)]
    · simp [inc,e,screen,diagonal_apply,h,eq_comm]
    · intro c _ n
      have p : a ≠ anchor l c := fun f => n (by rw [f,left_start])
      simp [inc,p]
  · have p (c : State M) : a ≠ anchor l c := by
      rintro rfl
      exact h (at_start _)
    simp [inc,p,screen,diagonal_apply,h]

lemma block_mul (A : Kernel (fine l M)) :
    (inc l M)ᵀ * (A * inc l M) = takeBlock l M A := by
  ext a b
  simp [mul_apply,inc,takeBlock,ite_mul,mul_ite]

lemma block_det (A : Kernel (fine l M)) :
    (1 + hinges l M * A).det = (1 + takeBlock l M A).det := by
  rw [← image_eq,Matrix.mul_assoc,det_one_add_mul_comm,Matrix.mul_assoc,block_mul]

lemma block_one (l : ℕ+) (M : Shape) :
    takeBlock l M 1 = 1 := by
  ext a b
  simp [takeBlock,one_apply,(anchor_inj l M).eq_iff]
end
end YMCS.Torus.WilsonFree.Layers
