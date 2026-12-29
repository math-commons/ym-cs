import BathDrift
/-!
# Instantiate the reversible heat bath on the spatial cut with the determinant index intact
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
variable {I : Type}
open Plane
variable {N : Shape} [TopologicalSpace J] [DiscreteTopology J]
variable (S : I → Set (Plane.Edge N)) (b : I → Bool)
variable [MeasurableSpace J] [BorelSpace J]
def moves : Blocks I (Links N × J) where
  move i := block (S i) (b i)
  cont _ := block_cont _ _
  flip _ := block_flip _ _
  again _ := overwrite _ _

abbrev baseLaw (N : Shape) (J : Type) [MeasurableSpace J] :=
  (sides N).prod (Measure.count (α:=J))

omit [TopologicalSpace J] [DiscreteTopology J] [BorelSpace J] in
lemma live [Nonempty J] : 0 < baseLaw N J Set.univ := by
  rw [baseLaw,← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul]
  exact pos_of_ne_zero (Measure.count_ne_zero Set.univ_nonempty)

variable [Fintype I] [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I]
  [BorelSpace I] [Nonempty J] {w : Links N × J → ℝ} (cw : Continuous w) (p : ∀ x, 0 < w x)

def refreshBlocks : Update (Links N × J) ((Links N × J) × I) :=
  (moves S b).bath cw p live

abbrev draws (N : Shape) (J I : Type) [MeasurableSpace J] [MeasurableSpace I] :=
  (baseLaw N J).prod (Measure.count (α:=I))

theorem reversible :
    MeasurePreserving (refreshBlocks S b cw p).swap
      ((baseLaw N J).prod (draws N J I)) ((baseLaw N J).prod (draws N J I)) :=
  (moves S b).bath_law cw p live (fun i => block_law (S i) (b i))

theorem refresh_generator {g : Links N × J → ℂ} (cg : Continuous g) (x : Links N × J) :
    (refreshBlocks S b cw p).image (draws N J I) w g x =
      ∑ i, (g x - (moves S b).conditionalMean (baseLaw N J) w g i x) :=
  (moves S b).generator cw p live cg x

end Exchange
end Jump

#print axioms Jump.Exchange.live
#print axioms Jump.Exchange.reversible
#print axioms Jump.Exchange.refresh_generator

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
