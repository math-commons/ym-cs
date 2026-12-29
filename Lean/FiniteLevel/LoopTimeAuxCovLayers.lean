import LoopTimeAuxCovExtension
/-!
# Fermionic Bridge.layer covariance on the ordinary and enlarged Fock spaces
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

variable {A B C D W : Mat I} (u : Wᴴ*W=1) (v : W*Wᴴ=1)
  (h : A*W=W*B) (r : C*W=W*D) (a : IsUnit A) (b : IsUnit B)

lemma layer_factor {B : Mat I} (C : Mat I) (h : IsUnit B) :
    Bridge.layer B C = B.det • exterior
      (SliceWeight.free (WilsonSlice.top C) (WilsonSlice.bottom I) B) := by
  simp only [Bridge.layer,SliceWeight.factor _ _ _ _ h,← blockDiagonal'_smul,exterior]
  rfl

include u v h r in
lemma swap_layer (p : A.PosSemidef) (q : B.PosSemidef) :
    Bridge.layer A C * turn Wᴴ = turn Wᴴ * Bridge.layer B D := by
  refine cov_extend Bridge.layer (layer_continuous continuous_fst continuous_snd) ?_ h p q
  intro P Q k i j
  change Bridge.layer P C * exterior (WilsonSlice.rotation Wᴴ) =
    exterior (WilsonSlice.rotation Wᴴ) * Bridge.layer Q D
  rw [layer_factor _ i,layer_factor _ j,Matrix.smul_mul,Matrix.mul_smul,
    swap_det u k,← ext_mul,← ext_mul,swap_free u v k r i j]

include u v h r in
lemma swap_sheet (p : A.PosSemidef) (q : B.PosSemidef) :
    sheet A C * spinLink Wᴴ = spinLink Wᴴ * sheet B D := by
  refine cov_extend sheet sheet_cont ?_ h p q
  intro P Q k i j
  rw [sheet_factor _ i,sheet_factor _ j,Matrix.smul_mul,Matrix.mul_smul,spinLink,
    swap_det u k,← ext_mul,← ext_mul,pad_mul,pad_mul,swap_free u v k r i j]

end Aux
end Charge

#print axioms Charge.Aux.layer_factor
#print axioms Charge.Aux.swap_layer
#print axioms Charge.Aux.swap_sheet

end YMCS.Torus.WilsonLoop.Time
