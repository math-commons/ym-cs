import SweepExchange
/-!
# An adjustable density threshold with a weighted error only on its exceptional pairs
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Sweep
open Jump Jump.Exchange Variance
variable (B C : Blocks Unit X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ} {f g : X → ℂ}
def excess (w : X → ℝ) (r : ℝ) (t : X × X) :=
  max (density w (B.move () t) - r * density w t) 0

def remainder (ν : Measure X) (w : X → ℝ) (f : X → ℂ) (r : ℝ) :=
  ∫ t, excess B w r t * ‖f t.1 - avg B ν w f t.1‖^2 ∂ν.prod ν

omit [T2Space X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    [SecondCountableTopology X] in
lemma excess_cont (cw : Continuous w) (r : ℝ) : Continuous (excess B w r) :=
  (((density_cont cw).comp (B.cont ())).sub (continuous_const.mul
    (density_cont cw))).max continuous_const

omit [T2Space X] in
lemma product (cw : Continuous w) (cf : Continuous f) :
    (∫ t, density w t * ‖f t.1‖^2 ∂ν.prod ν) =
      (∫ x, w x ∂ν) * (∫ x, w x * ‖f x‖^2 ∂ν) := by
  have c : Continuous (fun t : X × X => density w t * ‖f t.1‖^2) :=
    (density_cont cw).mul ((cf.comp continuous_fst).norm.pow 2)
  rw [integral_prod _ (continuous_int c)]
  simp only [density,integral_mul_const,integral_const_mul]
  simp_rw [mul_comm (w _) (∫ x, w x ∂ν),mul_assoc]
  rw [integral_const_mul]

variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

theorem trim (cf : Continuous f) (r : ℝ) :
    crossed B ν w f ≤ r * loss B ν w f + remainder B ν w f r := by
  let u := fun t : X × X => ‖f t.1 - avg B ν w f t.1‖^2
  have c : Continuous (fun x => f x - avg B ν w f x) := cf.sub (smooth B cw p z cf)
  have d : Continuous u := (c.comp continuous_fst).norm.pow 2
  have i : Integrable (fun t => r * (density w t * u t)) (ν.prod ν) :=
    continuous_int (continuous_const.mul ((density_cont cw).mul d))
  have j : Integrable (fun t => excess B w r t * u t) (ν.prod ν) :=
    continuous_int ((excess_cont B cw r).mul d)
  have k : Integrable (fun t => density w (B.move () t) * u t) (ν.prod ν) :=
    continuous_int (((density_cont cw).comp (B.cont ())).mul d)
  rw [loss,← product cw c,← integral_const_mul,remainder,← integral_add i j]
  apply integral_mono k (i.add j)
  intro t
  have y : 0 ≤ u t := sq_nonneg _
  rw [Pi.add_apply,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp (le_max_left _ _)) y

theorem local_bound (a : Valid B ν) (cf : Continuous f) (d : Reads B f) (r : ℝ) :
    spread ν w f ≤ ((1+r) * loss B ν w f + remainder B ν w f r) / 2 := by
  linarith only [twice B cw p z a cf d,trim B cw p z cf r]

end Sweep

#print axioms Sweep.excess_cont
#print axioms Sweep.product
#print axioms Sweep.trim
#print axioms Sweep.local_bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
