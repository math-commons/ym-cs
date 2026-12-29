import TiltStep
import TiltSelected
import SameAnalyticBall
import GibbsRegulator
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
open YMCS.MeanSeries ScoreRows.Propagation Conversion Angular TwoFields
variable {l : ℕ+} {M : Shape} {m₁ H₁ : ℝ}

/-- Closed angular cube, with the subspace topology. -/
abbrev AngleBox (M : Shape) (c : ℝ) := {u : AngleSlot M → ℝ // ‖u‖ ≤ c}

lemma factor_cont {b : ℝ} (s : Scale l m₁ H₁) (h : b ≤ 1)
    (i : Letter l M (AngleSlot M)) :
    Continuous (fun u : AngleBox M b => factors s (corners l M)
      (Conversion.coord (unitPoint u.val (unit_box (u.property.trans h)))) i) := by
  have e (u : AngleBox M b) (j) :
      Conversion.coord (unitPoint u.val (unit_box (u.property.trans h))) j =
        (u.val j : ℂ) := Occurrence.point _ _ _
  simp only [factors,TaylorLog.decorate,YMCS.Occurrence.power,Finsupp.prod,e]
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro j _
  have q : Continuous (fun a : AngleBox M b => a.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp q).pow _

end
end YMCS.Torus.Vacuum.Slice.Continuation
