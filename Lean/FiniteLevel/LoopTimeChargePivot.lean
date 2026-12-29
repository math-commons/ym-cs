import LoopTimeChargeVectors
/-!
# The signed twist loses at most one scalar factor in each spectral column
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

variable (F : Frame A) (h : Commute A P)
def diagVal (F : Frame A) (P X : Mat I) (i : I) :=
  (((vectors F P)ᴴ * X * vectors F P) i i).re

lemma nn (F : Frame A) (P : Mat I) {X : Mat I} (p : X.PosSemidef) (i : I) :
    0 ≤ diagVal F P X i :=
  (Complex.nonneg_iff.mp ((p.conjTranspose_mul_mul_same _).diag_nonneg)).1

lemma addAt (X Y : Mat I) (i : I) :
    diagVal F P (X+Y) i = diagVal F P X i + diagVal F P Y i := by
  simp [diagVal,mul_add,add_mul]

lemma scaleAt (c : ℝ) (X : Mat I) (i : I) :
    diagVal F P ((c:ℂ) • X) i = c * diagVal F P X i := by
  simp [diagVal]

lemma startAt (s : (S - (c:ℂ) • (1:Mat I)).PosSemidef) (i : I) :
    c * diagVal F P 1 i ≤ diagVal F P S i := by
  rw [← scaleAt]
  simpa [diagVal,mul_sub,sub_mul,sub_nonneg] using nn F P s i

include h
lemma pivot (a : A.PosSemidef) (p : 0 ≤ c)
    (s : (S - (c:ℂ) • (1:Mat I)).PosSemidef) (i : I) :
    c * F.e i * diagVal F P S i ≤ diagVal F P (S * A * S) i := by
  let D := S - (c:ℂ) • (1:Mat I)
  have v : D.PosSemidef := s
  have q : (D * A * D).PosSemidef := by
    simpa [v.isHermitian.eq] using a.conjTranspose_mul_mul_same D
  have e : S * A * S = D * A * D + (c:ℂ) • (A * D) + (c:ℂ) • (S * A) := by
    unfold D
    simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_sub]
    abel
  have r : diagVal F P (A * D) i = diagVal F P D i * F.e i := by
    simpa only [diagVal,Matrix.mul_assoc] using left_eigen F h D i a
  have t : diagVal F P (S * A) i = diagVal F P S i * F.e i := by
    simpa only [diagVal,Matrix.mul_assoc] using right_eigen F h S i
  rw [e,addAt,addAt,scaleAt,scaleAt,r,t]
  linarith only [nn F P q i,mul_nonneg p (mul_nonneg (nn F P v i) (F.nn i))]

end Charge

#print axioms Charge.nn
#print axioms Charge.addAt
#print axioms Charge.scaleAt
#print axioms Charge.startAt
#print axioms Charge.pivot

end YMCS.Torus.WilsonLoop.Time
