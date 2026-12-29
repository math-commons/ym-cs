import LoopTimeChargeTangent
/-!
# A first-order bound on the twisted one-step matrix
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
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

open Wall (root root_mul root_adj)
lemma pivot_tangent (h : Commute A P) (a : A.PosSemidef) (q : S.PosSemidef)
    (F : Frame A) (i : I) :
    2*F.e i*diagVal F P S i ≤ diagVal F P (S*A*S) i + F.e i * diagVal F P 1 i := by
  have v := a.conjTranspose_mul_mul_same (S-1)
  rw [conjTranspose_sub,q.isHermitian.eq,conjTranspose_one,sub_mul,one_mul,mul_sub,mul_one,
    sub_mul] at v
  have r : diagVal F P (A * S) i = diagVal F P S i * F.e i := by
    simpa only [diagVal,Matrix.mul_assoc] using left_eigen F h S i a
  have t : diagVal F P (S * A) i = diagVal F P S i * F.e i := by
    simpa only [diagVal,Matrix.mul_assoc] using right_eigen F h S i
  have u : diagVal F P A i = F.e i * diagVal F P 1 i := by
    simpa only [pow_one] using diag_pow h F 1 i
  have z (X Y : Mat I) : diagVal F P (X-Y) i = diagVal F P X i - diagVal F P Y i := by
    simp [diagVal,mul_sub,sub_mul]
  have b := nn F P v i
  rw [z,z,z,t,r,u] at b
  linarith

end Charge

#print axioms Charge.pivot_tangent

end YMCS.Torus.WilsonLoop.Time
