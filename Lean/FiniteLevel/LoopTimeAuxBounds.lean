import LoopTimeAuxEraseId
/-!
# An exterior rank-one shear costs at most three independently of dimension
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

namespace Aux

lemma norm_gram (A : Mat I) : ‖Aᴴ*A‖ = ‖A‖ * ‖A‖ :=
  CStarRing.norm_star_mul_self

lemma projection_norm (A : Mat I) (e : Aᴴ * A = A) : ‖A‖ ≤ 1 := by
  have h := norm_gram A
  rw [e] at h
  nlinarith

lemma gram_bound (A : Mat I) (e : (Aᴴ*A)ᴴ * (Aᴴ*A) = Aᴴ*A) : ‖A‖ ≤ 1 := by
  have h := projection_norm _ e
  rw [norm_gram] at h
  nlinarith

lemma exterior_bound (A : Mat I) (e : (Aᴴ*A)ᴴ * (Aᴴ*A) = Aᴴ*A) : ‖exterior A‖ ≤ 1 := by
  apply gram_bound
  rw [← ext_adj,← ext_mul,← ext_adj,← ext_mul,e]

lemma shear_bound {x y : I} (h : x ≠ y) {c : ℂ} (b : star c * c = 1) :
    ‖exterior (1+Matrix.single x y c)‖ ≤ 3 := by
  have d : ‖exterior (erasePair x y)‖ ≤ 1 := by
    apply exterior_bound
    simp only [erase_adj,erase_sq h]
  have q : ‖exterior (erasePair x y + Matrix.single x y c)‖ ≤ 1 := by
    apply exterior_bound
    rw [shear_gram h b]
    simp [Matrix.sub_mul,Matrix.mul_sub,conjTranspose_single]
  have u : ‖exterior (1:Mat I)‖ ≤ 1 := exterior_bound _ (by simp)
  rw [sub_eq_iff_eq_add.mp (shear_expansion x y c)]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add q d)) u).trans
    (by norm_num))

end Aux
end Charge

#print axioms Charge.Aux.norm_gram
#print axioms Charge.Aux.projection_norm
#print axioms Charge.Aux.gram_bound
#print axioms Charge.Aux.exterior_bound
#print axioms Charge.Aux.shear_bound

end YMCS.Torus.WilsonLoop.Time
