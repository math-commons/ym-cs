import CellSpin
import CellTemporal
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

def slot (a : Path N n) (i : Torus.Spin) : State N :=
  (point e (a.1.2,a.2),a.1.1,i)

def pack : Path N n ⊕ Path N n ≃ State N where
  toFun a := slot e (body a) (spin a)
  invFun p :=
    let a := ((p.2.1,((point e).symm p.1).1),((point e).symm p.1).2)
    if p.2.2 = 0 then Sum.inl a else Sum.inr a
  left_inv := by
    rintro (⟨⟨c,x⟩,t⟩|⟨⟨c,x⟩,t⟩) <;> simp [slot,body,spin]
  right_inv := by
    rintro ⟨x,c,i⟩
    fin_cases i <;> simp [slot,body,spin]

lemma regroups (U : Field N) :
    (dirac U).submatrix (pack e) (pack e) = spinor (shiftOn e U) := by
  ext a b
  simp only [dirac,submatrix_apply,of_apply,Equiv.apply_eq_iff_eq,spinor]
  rfl

end Plane

end Bridge

end
end YMCS.Torus
