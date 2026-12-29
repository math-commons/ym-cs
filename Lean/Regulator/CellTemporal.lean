import CellCoordinates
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

namespace Plane
open WilsonSlice
variable {N : Shape} {n : ℕ}

variable (e : (N 2).val = n+1)

lemma across (U : Field N) :
    shiftOn e U 2 = blockDiagonal (fun t => colour (line e U t)) *
      (TimeCycle.shift (Row N) ℂ n)ᵀ := by
  ext ⟨⟨c,x⟩,t⟩ ⟨⟨d,y⟩,s⟩
  simp only [shiftOn,of_apply,shift,point_time,sign_time,Equiv.apply_eq_iff_eq,
    Prod.mk.injEq,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul,
    zero_mul,sum_ite_eq,mem_univ,if_true,transpose_apply,Seam.seam_entry,Seam.move,
    Equiv.prodCongr_apply,colour,line]
  by_cases h : x = y
  · subst y
    by_cases w : t + 1 = s
    · subst s
      simp [mul_comm]
    · simp [w,Ne.symm w]
  · simp [h,Ne.symm h]

lemma across_star (U : Field N) :
    (shiftOn e U 2)ᴴ = TimeCycle.shift (Row N) ℂ n *
      (blockDiagonal (fun t => colour (line e U t)))ᴴ := by
  rw [across,conjTranspose_mul]
  congr 1
  ext i j
  simp [Seam.seam_entry,apply_ite star]

end Plane

end Bridge

end
end YMCS.Torus
