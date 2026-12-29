import StepConversion
import Mathlib.Analysis.SpecialFunctions.Exponential
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

open Colour YMCS.Ward.Link
open scoped Matrix.Norms.Operator

lemma lift_exp (Q : Block) (q : Q * Q = -1) (t : ℝ) :
    NormedSpace.exp (t • Q) = Real.cos t • (1:Block) + Real.sin t • Q := by
  let f := Complex.liftAux Q q
  have p : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have i : f Complex.I = Q := Complex.liftAux_apply_I Q q
  have c := NormedSpace.map_exp f p (t • Complex.I)
  rw [← Complex.exp_eq_exp_ℂ,Complex.real_smul,Complex.exp_ofReal_mul_I] at c
  have a (x : ℝ) : f (x:ℂ) = x • (1:Block) := by
    rw [show (x:ℂ) = x • (1:ℂ) by simp [Complex.real_smul],map_smul,map_one]
  rw [map_add,map_mul,map_mul,a,a,a,i,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul] at c
  exact c.symm

lemma imaginary (x : Triple) (h : ‖x‖ = 1) : lie x * lie x = -1 := by
  have a : (lie x).adjugate = -lie x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lie,algebra,adjugate_fin_two]
  have b := mul_adjugate (lie x)
  rw [a,mul_neg,Colour.measure,h] at b
  simpa using (neg_eq_iff_eq_neg.mp b)

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
