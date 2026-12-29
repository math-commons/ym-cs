import SweepFamily
/-!
# Alternating averages on the whole continuous field of rank-one columns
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
def cost (K : Kernel X Unit) (ν : Measure X) (w : X → ℝ) (r : ℝ) (n : ℕ) :=
  ∫ t, bill B C ν w r n (K.direction w t) ∂ν.prod ν

theorem variation (a : Valid B ν) (b : Valid C ν) (k : Covers B C) (l : Covers C B)
    (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
    (K : Kernel X Unit) (r : ℝ) (n : ℕ) :
    K.variation ν w ≤ cost B C K ν w r n := by
  have c := K.direction_cont cw p
  apply integral_mono (continuous_int (Update.joint_spread cw c))
    (continuous_int (bill_cont B C cw p z c r n))
  intro t
  exact bound B C cw p z a b k l (c.comp (continuous_const.prodMk continuous_id)) r n

open Plane
variable {N : Shape} [TopologicalSpace J] [DiscreteTopology J]
variable (S : Set (Plane.Edge N)) (b : Bool)

abbrev side : Blocks Unit (Links N × J) :=
  moves (fun _ => S) (fun _ => b)

omit [Fintype J] in
theorem complementary : Covers (side (J:=J) S b) (side Sᶜ (!b)) := by
  intro t z
  change (block S b ((block Sᶜ (!b) t).1,z)).1 = (block S b (t.2,z)).1
  apply Prod.ext
  · funext i
    by_cases h : i ∈ S <;>
      simp [block,Exchange.combined,Exchange.group,Exchange.back,Exchange.links,Exchange.take,h]
  cases b <;> rfl

variable [MeasurableSpace J] [BorelSpace J]

omit [BorelSpace J] in
theorem side_law : Valid (side (J:=J) S b) (baseLaw N J) :=
  block_law S b

end Sweep

#print axioms Sweep.variation
#print axioms Sweep.complementary
#print axioms Sweep.side_law

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
