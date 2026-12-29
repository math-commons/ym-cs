import LoopTimeChargeJensen
/-!
# Unnormalized eigenvectors carrying a commuting positive insertion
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

def vectors (F : Frame A) (P : Mat I) := root P * F.U

lemma vectors_sq (F : Frame A) (p : P.PosSemidef) :
    vectors F P * (vectors F P)ᴴ = P := by
  rw [vectors,conjTranspose_mul,root_adj,← Matrix.mul_assoc,Matrix.mul_assoc (root P),
    F.right,mul_one,root_mul p]

lemma vectors_eigen (F : Frame A) (h : Commute A P) :
    A * vectors F P = vectors F P * YMCS.StripPrice.Cut.diag F.e := by
  have x : Commute A (root P) := (h.symm.cfcₙ_nnreal NNReal.sqrt).symm
  rw [vectors,← Matrix.mul_assoc,x.eq,Matrix.mul_assoc,
    show A * F.U = F.U * YMCS.StripPrice.Cut.diag F.e by
      conv_lhs => lhs;rw [F.split]
      rw [Matrix.mul_assoc,F.left,mul_one],Matrix.mul_assoc]

variable (F : Frame A) (h : Commute A P)
include h

lemma right_eigen (X : Mat I) (i : I) :
    (((vectors F P)ᴴ * X * A * vectors F P) i i).re =
      (((vectors F P)ᴴ * X * vectors F P) i i).re * F.e i := by
  rw [Matrix.mul_assoc _ A (vectors F P),vectors_eigen F h,← Matrix.mul_assoc,
    YMCS.StripPrice.Cut.diag,mul_diagonal]
  simp

lemma left_eigen (X : Mat I) (i : I) (a : A.PosSemidef) :
    (((vectors F P)ᴴ * A * X * vectors F P) i i).re =
      (((vectors F P)ᴴ * X * vectors F P) i i).re * F.e i := by
  have z : (vectors F P)ᴴ * A = YMCS.StripPrice.Cut.diag F.e * (vectors F P)ᴴ := by
    have y := congrArg conjTranspose (vectors_eigen F h)
    have b : star (fun i => (F.e i:ℂ)) = (fun i => (F.e i:ℂ)) := by funext i; simp
    simpa [a.isHermitian.eq,YMCS.StripPrice.Cut.diag,b] using y
  rw [z,Matrix.mul_assoc,Matrix.mul_assoc,YMCS.StripPrice.Cut.diag,diagonal_mul]
  simp [mul_comm,Matrix.mul_assoc]

end Charge

#print axioms Charge.vectors_sq
#print axioms Charge.vectors_eigen
#print axioms Charge.right_eigen
#print axioms Charge.left_eigen

end YMCS.Torus.WilsonLoop.Time
