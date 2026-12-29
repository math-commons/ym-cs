import JumpDistance
/-!
# Regroup two independent cuts into a pair of spatial fields and a pair of spin labels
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
variable {Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure X) (ν : Measure Y) (σ : Measure Z)
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

omit [TopologicalSpace X] in
lemma twist :
    MeasurePreserving (fun p : X × Y × Z => (p.2.1,p.1,p.2.2))
      (μ.prod (ν.prod σ)) (ν.prod (μ.prod σ)) :=
  (measurePreserving_prodAssoc ν μ σ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id σ)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν σ)))

def group (p : (X × Y) × X × Y) := ((p.1.1,p.2.1),p.1.2,p.2.2)
def back (p : (X × X) × Y × Y) := ((p.1.1,p.2.1),p.1.2,p.2.2)

omit [TopologicalSpace X] in
lemma law :
    MeasurePreserving group ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) :=
  (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ (ν.prod ν))).comp
    (((MeasurePreserving.id μ).prod (twist ν μ ν)).comp
      (measurePreserving_prodAssoc μ ν (μ.prod ν)))

omit [TopologicalSpace X] in
lemma undo :
    MeasurePreserving back ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) :=
  (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν (μ.prod ν))).comp
    (((MeasurePreserving.id μ).prod (twist μ ν ν)).comp
      (measurePreserving_prodAssoc μ μ (ν.prod ν)))

def combined (P : X × X → X × X) (Q : Y × Y → Y × Y) := back ∘ Prod.map P Q ∘ group

omit [TopologicalSpace X] in
theorem combined_law {P : X × X → X × X} {Q : Y × Y → Y × Y}
    (a : MeasurePreserving P (μ.prod μ) (μ.prod μ))
    (b : MeasurePreserving Q (ν.prod ν) (ν.prod ν)) :
    MeasurePreserving (combined P Q) ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) :=
  (undo μ ν).comp ((a.prod b).comp (law μ ν))

end Exchange
end Jump

#print axioms Jump.Exchange.twist
#print axioms Jump.Exchange.law
#print axioms Jump.Exchange.undo
#print axioms Jump.Exchange.combined_law

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
