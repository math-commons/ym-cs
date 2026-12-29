import LoopTimeAuxSDContinuous
/-!
# Linearity and the exact normalization at the physical level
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

variable (e : (N 2).val = n+1)

variable (x y : Base N) (p q : Bool) (s t : T n)

open Track Interlace
variable {β : ℝ} {f : T n → Links N → ℂ}

variable (β : ℝ) (k : ℕ) {F G H : Field N → ℂ}

lemma line_int (a : ∀ i, Continuous (f i)) (u : Continuous F) :
    Integrable (fun U => (Torus.gauge β U:ℂ) *
      (Watch.spatial e f U * F U * (dirac U).det^k)) (prior N) :=
  ((Complex.continuous_ofReal.comp (gauge_continuous β)).mul
    (((spatial_cont e a).mul u).mul (dirac_continuous.matrix_det.pow k))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

lemma line_add (a : ∀ i, Continuous (f i)) (u : Continuous F) (v : Continuous G) :
    lineMean e β k f (fun U => F U + G U) = lineMean e β k f F + lineMean e β k f G := by
  unfold lineMean
  simp only [mul_add,add_mul]
  rw [integral_add (line_int e β k a u) (line_int e β k a v),add_div]

lemma line_scale (c : ℂ) (F : Field N → ℂ) :
    lineMean e β k f (fun U => c * F U) = c * lineMean e β k f F := by
  have y (U : Field N) :
      (Torus.gauge β U:ℂ) * (Watch.spatial e f U * (c * F U) * (dirac U).det^k) =
      c * ((Torus.gauge β U:ℂ) * (Watch.spatial e f U * F U * (dirac U).det^k)) := by ring
  unfold lineMean
  simp_rw [y]
  rw [integral_const_mul,mul_div_assoc]

lemma line_det : lineMean e β k f (fun U => (dirac U).det) =
    expectation β ((k+1:ℕ):ℤ) (Watch.spatial e f) := by
  unfold lineMean expectation
  congr 1
  apply integral_congr_ae
  refine .of_forall fun U => ?_
  simp only [density,determinant,if_neg (show ¬((k+1:ℕ):ℤ)<0 by omega),Int.natAbs_natCast,
    pow_succ]
  ring

end Aux
end Charge

#print axioms Charge.Aux.line_int
#print axioms Charge.Aux.line_add
#print axioms Charge.Aux.line_scale
#print axioms Charge.Aux.line_det

end YMCS.Torus.WilsonLoop.Time
