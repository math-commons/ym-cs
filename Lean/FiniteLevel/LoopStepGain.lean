import LoopStepEnergy
/-!
# Cancelling the middle deficit by the reflected difference of two straight arcs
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

namespace Step
open Reference Vacuum.Forest

namespace Band
open Real

lemma regularized_schwarz {a b c τ : ℝ} {m : ℝ}
    (p : ∀ u v : ℝ, -(τ*(u^2+m^2*v^2)) ≤ a*u^2+2*b*u*v+c*v^2) :
    |b| ≤ √(a+τ)*√(c+τ*m^2) := by
  rw [abs_le]
  constructor
  · rw [neg_le]
    apply Fan.cross
    intro u v
    linarith only [p u (-v)]
  apply Fan.cross
  intro u v
  linarith only [p u v]

lemma next_deficit {q d u b : ℝ}
    (p : ∀ x y : ℝ, 0 ≤ q*x^2+2*(u-b)*x*y+(2*u-d)*y^2) :
    d ≤ q + 2*|b| := by
  linarith only [p 1 (-1),le_abs_self b]

theorem gain {q d u b a c τ m α γ : ℝ}
    (g : ∀ x y : ℝ, 0 ≤ q*x^2+2*(u-b)*x*y+(2*u-d)*y^2)
    (p : ∀ x y : ℝ, -(τ*(x^2+m^2*y^2)) ≤ a*x^2+2*b*x*y+c*y^2)
    (v : a+τ ≤ α) (w : c+τ*m^2 ≤ γ) :
    d ≤ q + 2*(√α*√γ) := by
  refine (next_deficit g).trans <| add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((regularized_schwarz p).trans ?_) (by norm_num))
  exact mul_le_mul (Real.sqrt_le_sqrt v) (Real.sqrt_le_sqrt w) (by positivity) (by positivity)

end Band

end Step

#print axioms Step.Band.regularized_schwarz
#print axioms Step.Band.next_deficit
#print axioms Step.Band.gain

end YMCS.Torus.WilsonLoop.Time
