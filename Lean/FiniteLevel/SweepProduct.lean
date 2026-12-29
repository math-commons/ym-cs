import SweepMarginal
/-!
# The density after one exchange is a product of complementary marginal integrals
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
omit [T2Space X] in
theorem independent_blocks (a : Valid B ν) (cw : Continuous w)
    (u : ∀ x y z, (B.move () (x,(B.move () (y,z)).1)).1 = (B.move () (x,z)).1)
    (v : ∀ x y z, (B.move () (x,(B.move () (y,z)).1)).2 = (B.move () (x,y)).2)
    (k : ∀ x y, (B.move () (x,y)).2 = (C.move () (x,y)).1) (x : X) :
    marginal B ν w x * (ν.real Set.univ) = B.normAt ν w () x * C.normAt ν w () x := by
  let H := fun y => density w (B.move () (x,y))
  have ch : Continuous H := ((density_cont cw).comp (B.cont ())).comp
    (continuous_const.prodMk continuous_id)
  have i : Integrable (fun t : X × X => H t.1) (ν.prod ν) :=
    continuous_int (ch.comp continuous_fst)
  have j : Integrable (fun t : X × X => H (B.move () t).1) (ν.prod ν) :=
    continuous_int (ch.comp (B.cont ()).fst)
  have e := Momentum.rearranged a i
  rw [integral_prod _ j,integral_prod _ i] at e
  have p (y z) : H (B.move () (y,z)).1 =
      w (B.move () (x,z)).1 * w (C.move () (x,y)).1 := by
    rw [show H = (fun t => density w (B.move () (x,t))) from rfl]
    simp only [density,u,v,k]
  simp only [p,integral_mul_const,integral_const_mul,integral_const,smul_eq_mul] at e
  rw [mul_comm]
  exact e.symm

open Plane
variable {N : Shape} [TopologicalSpace J] [DiscreteTopology J]
variable (S : Set (Plane.Edge N)) (b : Bool)
variable [MeasurableSpace J] [BorelSpace J]

theorem factor {w : Links N × J → ℝ} (cw : Continuous w) (x : Links N × J) :
    marginal (side S b) (baseLaw N J) w x * ((baseLaw N J).real Set.univ) =
      (side S b).normAt (baseLaw N J) w () x * (side Sᶜ (!b)).normAt (baseLaw N J) w () x := by
  apply independent_blocks _ _ (side_law S b) cw
  all_goals
    intros
    apply Prod.ext
    · funext i
      by_cases h : i ∈ S <;>
        simp [side,moves,block,Exchange.combined,Exchange.group,Exchange.back,Exchange.links,
          Exchange.take,h]
    cases b <;> rfl

end Sweep

#print axioms Sweep.independent_blocks
#print axioms Sweep.factor

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
