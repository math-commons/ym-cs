import FacetVariance
import FlowCurvature
/-!
# Nonnegative signed energy fluctuations and convexity of the finite-volume log trace
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

variable {β x y : ℝ} {k : ℤ}

theorem faces (d : EvenBox N) (b : 0 ≤ β) (k : ℤ)
    (f : Place N → Field N → ℝ)
    (a : ∀ e, Continuous (f e)) (u : ∀ e U V, agree e U V → f e U = f e V) :
    let X : Field N → ℝ := fun U => ∑ e, f e U
    (expectation β k (fun U => (X U : ℂ))).im = 0 ∧ mean β k X ^ 2 ≤ moment β k X := by
  have v : phases β k (fun U => ∑ e, f e U) := wave d β k f a u
  have c : Continuous (fun U => ∑ e, f e U) := continuous_finsetSum _ (fun e _ => a e)
  exact ⟨(v.positive b c).1,v.variance b c⟩

lemma mean_energy (N : Shape) (k : ℤ) (β : ℝ) :
    mean β k (energy (N:=N)) = Flow.energySum k N β := by
  apply neg_injective
  rw [← Flow.negative,Stencil.slope,mean]
  have e : expectation (N:=N) β k Stencil.heatSource =
      -(expectation (N:=N) β k (fun U => (energy U:ℂ))) := by
    simp only [expectation,Stencil.heatSource,mul_neg,integral_neg,neg_div]
  rw [e,Complex.neg_re]

theorem variance_nn (d : EvenBox N) (k : ℤ) (b : 0 ≤ β) :
    0 ≤ Flow.fluctuation N k β := by
  have v := (faces d b k (mark true) (mark_cont true) (fun _ _ _ h => agree_mark h)).2
  rw [Flow.fluctuation,sub_nonneg,← mean_energy]
  simpa only [sum_mark,Flow.second,moment] using v

theorem monotone (d : EvenBox N) (k : ℤ) :
    MonotoneOn (Stencil.slope N k) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=Flow.fluctuation N k)
    (convex_Ioi 0) (fun x h => (Flow.slope_derivative N k h).continuousAt.continuousWithinAt)
    (fun x h => (Flow.slope_derivative N k (interior_subset h)).hasDerivWithinAt) ?_
  exact fun x h => variance_nn d k (le_of_lt (interior_subset h : 0 < x))

theorem convex (d : EvenBox N) (k : ℤ) :
    ConvexOn ℝ (Set.Ici 0) (fun x => log (Z N x k).re) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (fun x h => (Stencil.logarithmic N k h).continuousAt.continuousWithinAt)
    (fun x h => (Stencil.logarithmic N k (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  intro x hx y hy e
  rw [(Stencil.logarithmic N k (le_of_lt hx)).deriv,(Stencil.logarithmic N k (le_of_lt hy)).deriv]
  exact monotone d k hx hy e

#print axioms faces
#print axioms mean_energy
#print axioms variance_nn
#print axioms monotone
#print axioms convex
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
