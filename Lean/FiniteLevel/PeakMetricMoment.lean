import PeakMetricPath
import LevelVarySum
/-!
# Pay the second path moment from half the exponential decay rate
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

open YMCS.FourierMinimum
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
open YMCS.Torus.Schur.Window
open YMCS.Ward.Path
open scoped ComplexConjugate
variable {C : Schur.Cov M} {β τ : ℝ} {p : Mode M} {ζ : ℂ}

open YMCS.Level.PureGuard
open Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.HighForm.Series YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity
open Real

lemma site_budget (ha : 0 < a) (y : Site M) :
    ∑ x, exp (-a * dist (locate x) (locate y)) ≤ Mixed.volume a := by
  simpa [linksPrice,Mixed.point,fineMark] using linksPrice_sum {(y,0)} ha

def decayPrice (a : ℝ) := (4/a)^2 * exp (a/2)

theorem decay_polynomial (ha : 0 < a) (hd : 0 ≤ d) :
    exp (-a*d) * (d+1)^2 ≤ decayPrice a * exp (-(a/2)*d) := by
  have y : d+1 ≤ 4/a * exp (a*(d+1)/4) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [Real.add_one_le_exp (a*(d+1)/4)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y 2)
    (exp_pos (-a*d)).le).trans_eq ?_
  rw [mul_pow,← exp_nat_mul,decayPrice,mul_left_comm,mul_assoc,← exp_add,← exp_add]
  norm_num
  ring_nf
  simp

#print axioms site_budget
#print axioms decay_polynomial

end YMCS.Peak.Lattice
