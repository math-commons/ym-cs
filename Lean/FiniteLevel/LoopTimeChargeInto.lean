import LoopTimeChargeOpFusion
/-!
# All propagating states acquire high-character images in the contact space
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
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer
variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem mode_into_contact (i : ℕ) (l : 2*k < m) (x : Transfer.support A.flow) :
    modeOp A i m x ∈ contact A.flow := by
  have z : Transfer.project A.flow (modeOp A i m x) = 0 :=
    DFunLike.congr_fun (compressed_mode A h a v i l) x
  change A.flow.T 1 _ = 0
  rw [← propagate_project _ zero_lt_one,z,Submodule.coe_zero,map_zero]

theorem mode_interchange (i : ℕ) {r n : ℕ} (l : 2*k < r+n+2)
    (x y : Transfer.support A.flow) :
    ⟪modeOp A i (r+1) x,modeOp A i (n+1) y⟫_ℂ =
      ⟪modeOp A i r x,modeOp A i n y⟫_ℂ := by
  have t (s : ℕ) : ContinuousLinearMap.adjoint (modeOp A i s) = modeOp A i s :=
    mode_adjoint A i s
  have z := (Submodule.mem_orthogonal _ _).mp x.property _ (mode_into_contact A h a v i l y)
  have q : ⟪(x:E),modeOp A i (r+n+2) y⟫_ℂ = 0 := by rw [← inner_conj_symm,z,map_zero]
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right
    (modeOp A i r),t,t,← mul_apply_eq_comp,op_fusion,_root_.add_apply,
    inner_add_right,q,add_zero]
  rfl

end Charge

#print axioms Charge.mode_into_contact
#print axioms Charge.mode_interchange

end YMCS.Torus.WilsonLoop.Time
