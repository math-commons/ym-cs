import SweepPair
/-!
# Exact crossed density formula for the residual after the complementary projection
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
def density (w : X → ℝ) (t : X × X) := w t.1 * w t.2

def crossed (ν : Measure X) (w : X → ℝ) (f : X → ℂ) :=
  ∫ t, density w (B.move () t) * ‖f t.1 - avg B ν w f t.1‖^2 ∂ν.prod ν

def Reads (f : X → ℂ) := ∀ t, f (B.move () t).1 = f t.2

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] in
theorem density_cont (cw : Continuous w) :
    Continuous (density w) := (cw.comp continuous_fst).mul (cw.comp continuous_snd)

variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

theorem swap_cost (a : Valid B ν) (cf : Continuous f) (d : Reads B f) :
    crossed B ν w f = spread ν w f + spread ν w (avg B ν w f) := by
  let g := avg B ν w f
  have cg : Continuous g := smooth B cw p z cf
  have q := independent cw cg cf (mean B cw p z a cf)
  have u := Momentum.rearranged a (continuous_int (two_cont cw cg cf))
  have v (t : X × X) : two w g f (B.move () t) =
      density w (B.move () t) * ‖f t.1 - avg B ν w f t.1‖^2 := by
    have e : f (B.move () t).2 = f t.1 := by
      rw [← d (B.move () t),B.flip _ _]
    have j : g (B.move () t).1 = avg B ν w f t.1 := B.mean_same f () t.1 t.2
    rw [two,j,e,norm_sub_rev]
    rfl
  simp only [v] at u
  rw [crossed,u,q,add_comm]

theorem twice (a : Valid B ν) (cf : Continuous f) (d : Reads B f) :
    2 * spread ν w f = loss B ν w f + crossed B ν w f := by
  linarith only [drop B cw p z a cf,swap_cost B cw p z a cf d]

end Sweep

#print axioms Sweep.density_cont
#print axioms Sweep.swap_cost
#print axioms Sweep.twice

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
