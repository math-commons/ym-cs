import LoopTimeAuxSourceOp
/-!
# Color covariance for both spin components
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

def component (p : Bool) (x : Base N) (c : Color) : X (Row N) :=
  if p then .inl (c,x) else .inr (c,x)
def create (p : Bool) (x : Base N) (c : Color) :=
  srcOp (ket (component p x c))

lemma colour_ket (g : Line N) (p : Bool) (x : Base N) (c : Color) :
    WilsonSlice.rotation (colour g⁻¹) * ket (component p x c) =
      (g x).val 0 c • ket (component p x 0) + (g x).val 1 c • ket (component p x 1) := by
  rw [colour_inv,WilsonSlice.rotation,conjTranspose_conjTranspose]
  ext (⟨a,y⟩|⟨a,y⟩) ⟨⟩ <;> unfold ket <;> rw [mul_single_apply_same] <;>
    cases p <;> fin_cases a <;>
      simp [component,Matrix.single,colour,blockDiagonal_apply] <;> by_cases h : y = x <;>
        simp [h,Ne.symm]

lemma create_cov (g : Line N) (p : Bool) (x : Base N) (c : Color) :
    spinLink (colour g⁻¹) * create p x c =
    ((g x).val 0 c • create p x 0 + (g x).val 1 c • create p x 1) * spinLink (colour g⁻¹) := by
  unfold create spinLink
  rw [src_move,colour_ket,src_linear]

end Aux
end Charge

#print axioms Charge.Aux.colour_ket
#print axioms Charge.Aux.create_cov

end YMCS.Torus.WilsonLoop.Time
