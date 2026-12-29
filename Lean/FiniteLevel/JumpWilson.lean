import JumpMixture
/-!
# Actual block proposals on the Haar field and counting measure on determinant indices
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

namespace Jump
namespace Exchange
open Plane
variable {N : Shape} [TopologicalSpace J] [DiscreteTopology J]

def spin (b : Bool) : J × J → J × J := if b then Prod.swap else id
def block (S : Set (Plane.Edge N)) (b : Bool) :
    (Plane.Links N × J) × (Plane.Links N × J) → (Plane.Links N × J) × (Plane.Links N × J) :=
  combined (links S) (spin b)

variable (S : Set (Plane.Edge N)) (b : Bool)

omit [Fintype J] in
lemma block_cont : Continuous (block (J:=J) S b) :=
  combined_cont (links_cont S) (continuous_of_discreteTopology)

omit [Fintype J] [TopologicalSpace J] [DiscreteTopology J] in
lemma block_flip : Function.Involutive (block (J:=J) S b) := by
  apply combined_flip (links_flip S)
  cases b <;> exact fun _ => rfl

omit [Fintype J] [TopologicalSpace J] [DiscreteTopology J] in
lemma overwrite (x y z : Links N × J) :
    (block S b ((block S b (x,y)).1,z)).1 = (block S b (x,z)).1 := by
  apply Prod.ext
  · funext i
    simp only [block,combined,Function.comp_apply,group,back,Prod.map_apply,links,take]
    split <;> rfl
  cases b <;> rfl

variable [MeasurableSpace J] [BorelSpace J]

omit [TopologicalSpace J] [DiscreteTopology J] [BorelSpace J] in
theorem block_law :
    MeasurePreserving (block (J:=J) S b)
      ((Kernel.extended (sides N)).prod (Kernel.extended (sides N)))
      ((Kernel.extended (sides N)).prod (Kernel.extended (sides N))) := by
  haveI : (sides N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  apply combined_law _ _ (links_law S (sides N))
  cases b
  · exact MeasurePreserving.id _
  exact Measure.measurePreserving_swap

end Exchange
end Jump

#print axioms Jump.Exchange.block_cont
#print axioms Jump.Exchange.block_flip
#print axioms Jump.Exchange.overwrite
#print axioms Jump.Exchange.block_law

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
