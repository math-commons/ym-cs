import LoopTimeAuxCCSpace
import BeamRound
/-!
# Polynomials integrated against an endpoint spectral measure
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

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

lemma band_integrable (μ : FiniteMeasure Band) (P : ℝ[X]) :
    Integrable (fun x : Band => P.eval (x:ℝ)) (μ:Measure Band) :=
  (P.toContinuousMapOn Band).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma band_polynomial (h : ∀ n : ℕ, heat μ n = heat ν n) (P : ℝ[X]) :
    (∫ x : Band, P.eval (x:ℝ) ∂(μ:Measure Band)) =
      ∫ x : Band, P.eval (x:ℝ) ∂(ν:Measure Band) := by
  induction P using Polynomial.induction_on' with
  | add p q ih jh =>
    simp only [Polynomial.eval_add]
    rw [integral_add (band_integrable μ p) (band_integrable μ q),
      integral_add (band_integrable ν p) (band_integrable ν q),ih,jh]
  | monomial n c =>
    have t := h n
    simp only [heat,Real.rpow_natCast] at t
    simp only [Polynomial.eval_monomial,integral_const_mul,t]

lemma band_cont (μ : FiniteMeasure Band) :
    Continuous (fun f : C(Band, ℝ) => ∫ x, f x ∂(μ:Measure Band)) := by
  rw [continuous_iff_continuousAt]
  intro f
  refine continuousAt_of_dominated (F:=fun g : C(Band, ℝ) => fun x => g x)
    (bound:=fun _ => ‖f‖+1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun g => g.continuous.aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖f‖ < ‖f‖+1 by linarith))] with g hg
    exact Eventually.of_forall fun x => (g.norm_coe_le_norm x).trans hg.le
  exact Eventually.of_forall fun x => (show Continuous (fun g : C(Band,ℝ) => g x) by fun_prop).continuousAt

end Aux
end Charge

#print axioms Charge.Aux.band_polynomial
#print axioms Charge.Aux.band_cont

end YMCS.Torus.WilsonLoop.Time
