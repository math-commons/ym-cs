import LoopStepOperatorRiesz
/-!
# Closed symmetric realization of the weighted Wilson form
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

namespace Insertion
open scoped ComplexInnerProductSpace

variable {U H : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Form
variable [CompleteSpace H] (F : Form U H)

def data : Data U H where
  scale := F.scale
  injective := F.injective
  dense := F.dense
  field := F.arise
  symmetry x y := (F.pairing x y).trans (F.flipped x y).symm

theorem realized (x y : U) :
    ⟪F.scale x,F.data.op (F.data.embed y)⟫ = F.value x y := by
  rw [Data.on_history]
  exact F.flipped x y

theorem symmetric_extension :
    ∃ W : H →ₗ.[ℂ] H, Dense (W.domain : Set H) ∧ W.IsClosed ∧
      W.IsFormalAdjoint W ∧ (∀ x : U, ∃ p : W.domain, (p:H) = F.scale x ∧
        ∀ y : U, ⟪F.scale y,W p⟫ = F.value y x) := by
  refine ⟨F.data.op.closure,F.data.dense_closure,F.data.closed,F.data.closed_symmetric,?_⟩
  intro x
  obtain ⟨p,h,g⟩ := F.data.op.closure.mem_graph_iff.mp (F.data.graph_input x)
  refine ⟨p,h,fun y => ?_⟩
  rw [g]
  exact F.flipped y x

theorem uniqueness {W : H →ₗ.[ℂ] H} {p : W.domain} {x : U}
    (w : ∀ y : U, ⟪W p,F.scale y⟫ = F.value x y) :
    W p = F.data.op (F.data.embed x) := by
  rw [Data.on_history]
  exact F.unique w

end Form
end Insertion
end Step

#print axioms Step.Insertion.Form.realized
#print axioms Step.Insertion.Form.symmetric_extension
#print axioms Step.Insertion.Form.uniqueness

end YMCS.Torus.WilsonLoop.Time
