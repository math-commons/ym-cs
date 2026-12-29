import CellModel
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

open Vacuum.Forest.Coupling
variable {β : ℝ} {F : AllMat (Row N) → Mat J}

lemma norm_copies (k : ℤ) (U : Field N) :
    (↑(‖determinant k U‖^2) : ℂ) = (↑(‖(dirac U).det‖^2) : ℂ)^k.natAbs := by
  unfold determinant
  rw [norm_pow,← Complex.ofReal_pow,pow_right_comm]
  split <;> simp

/-- The polynomial approximation changes only the face factors.
Every temporal link is retained as an independent argument. -/
theorem model_identity (e : (N 2).val = n+1)
    (p : 0 ≤ β) (j : ℕ) (k : ℤ) (h : Copies k.natAbs F) (U : Field N) :
    (model p j h).walk (links e U) (line e U) = (regulated β j k U : ℂ) := by
  unfold Open.walk
  simp_rw [model_step]
  rw [product_smul,trace_smul,product_trace h,smul_eq_mul,regulated,Complex.ofReal_mul,
    norm_copies,trace_identity e,all_faces e]
  rfl

end Plane

end Bridge

end
end YMCS.Torus
