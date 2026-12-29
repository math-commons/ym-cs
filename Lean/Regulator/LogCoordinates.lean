import MatchedForms
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate
namespace YMCS.Torus.Vacuum.Angular
open Colour Prediction Germ
noncomputable section

abbrev R := Axis → ℝ
def get (U : SU) : R := fun i => (U.val 0 0).re⁻¹ * (color U.val i).re
def put (z : R) := Colour.move (WithLp.toLp 2 z)
def test (z : R) := get (put z)

lemma get_one : get 1 = 0 := by funext i; simp [get,color,one_apply]
lemma put_zero : put 0 = 1 := move_zero
lemma test_zero : test 0 = 0 := by rw [test,put_zero,get_one]

lemma put_at : LinkAt put 0 := analytic_move
  ((contDiffAt_piLp 2).mpr fun i => contDiffAt_pi.mp contDiffAt_id i)

lemma get_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {U : E → SU}
    (h : LinkAt U x) (e : U x = 1) : ContDiffAt ℝ ω (fun z => get (U z)) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply ((real (h 0 0)).inv (by simp [e])).mul
  unfold color
  split_ifs <;> simp only [Complex.ofReal_re]
  · exact imag (h 0 0)
  · exact real (h 0 1)
  · exact imag (h 0 1)

theorem analytic : ContDiffAt ℝ ω test 0 := get_at put_at put_zero

lemma ray (v : R) : HasDerivAt (fun t : ℝ => test (t • v)) v 0 := by
  have m (i j : Color) : HasDerivAt (fun t : ℝ => (put (t • v)).val i j) (algebra v i j) 0 :=
    (move_jet (WithLp.toLp 2 v)).2 i j
  have a : HasDerivAt (fun t : ℝ => ((put (t • v)).val 0 0).re) 0 0 := by
    have e := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (m 0 0)
    simpa [algebra] using! e
  have b (i : Axis) : HasDerivAt (fun t : ℝ => (color (put (t • v)).val i).re) (v i) 0 := by
    fin_cases i
    · simpa [algebra,color] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (m 0 0)
    · simpa [algebra,color] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (m 0 1)
    · simpa [algebra,color] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (m 0 1)
  apply hasDerivAt_pi.mpr
  intro i
  have h := (a.inv (by simp [put_zero])).mul (b i)
  simpa [test,get,put_zero] using! h

theorem linear : HasFDerivAt test ((ContinuousLinearEquiv.refl ℝ R) : R →L[ℝ] R) 0 := by
  have d := (analytic.differentiableAt (by simp)).hasFDerivAt
  have e : fderiv ℝ test 0 = ((ContinuousLinearEquiv.refl ℝ R) : R →L[ℝ] R) := by
    apply ContinuousLinearMap.ext
    intro v
    have line : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have u : HasDerivAt (fun t : ℝ => test (t • v)) (fderiv ℝ test 0 v) 0 := by
      exact (show HasFDerivAt test (fderiv ℝ test 0) ((0:ℝ) • v) by
        simpa using d).comp_hasDerivAt 0 line
    exact u.unique (ray v)
  rwa [← e]

end
end YMCS.Torus.Vacuum.Angular
