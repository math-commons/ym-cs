import LoopTimeAuxCCPlane
/-!
# Translation of adjugates and the signed thermal functional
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

open Torus.Rigid WilsonFree

lemma twist_sq (v : Site N) : twists v * twists v = 1 := by
  rw [twists,diagonal_mul_diagonal]
  simp [phase_sq]

lemma slide_adjugate (v : Site N) (U : Field N) (a b : State N) :
    (dirac (Rigid.slide v U)).adjugate a b =
      Rigid.phase v a.1 * (dirac U).adjugate (Rigid.lift v a) (Rigid.lift v b) *
        Rigid.phase v b.1 := by
  have h : twists v * (dirac U).submatrix (Rigid.lift v) (Rigid.lift v) =
      dirac (Rigid.slide v U) * twists v := by
    rw [dirac_turn,Matrix.mul_assoc,twist_sq,Matrix.mul_one]
  have u := adj_commute _ _ _ _ (twist_sq v) h
  rw [adjugate_submatrix_equiv_self] at u
  have m := congrArg (fun M => M * twists v) u
  rw [Matrix.mul_assoc (dirac _).adjugate,twist_sq,Matrix.mul_one] at m
  rw [← m,twists,mul_diagonal,diagonal_mul,submatrix_apply]

lemma plain_slide (v : Site N) (β : ℝ) (k : ℕ) {F : Field N → ℂ} (h : Continuous F) :
    plain β k F = plain β k (fun U => F (Rigid.slide v U)) := by
  have g (U : Field N) : Torus.gauge β (Rigid.slide v U) = Torus.gauge β U :=
    (cyclic_gauge β _).symm.trans (gauge_reindex v cycle β U)
  have d (U : Field N) : (dirac (Rigid.slide v U)).det^k = (dirac U).det^k := by
    simpa only [determinant,if_neg (show ¬(k:ℤ)<0 by omega),Int.natAbs_natCast] using
      slide_det v k U
  have a : Continuous (fun U => (Torus.gauge β U:ℂ) * (F U * (dirac U).det ^ k)) :=
    (Complex.continuous_ofReal.comp (gauge_continuous β)).mul
      (h.mul (dirac_continuous.matrix_det.pow k))
  rw [plain,plain]
  congr 1
  conv_lhs =>
    rw [← (slide_law v).map_eq,integral_map
      (slide_law v).measurable.aemeasurable a.aestronglyMeasurable]
  simp only [g,d]

end Aux
end Charge

#print axioms Charge.Aux.twist_sq
#print axioms Charge.Aux.slide_adjugate
#print axioms Charge.Aux.plain_slide

end YMCS.Torus.WilsonLoop.Time
