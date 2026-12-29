import LoopStepSpatialFamily
/-!
# Closable test insertions before any energy smoothing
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

namespace Spatial
open scoped ComplexInnerProductSpace

variable {I U H : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Family
variable (A : Family I U H)

theorem included (i : I) : A.op i ≤ (A.op i).closure := (A.op i).le_closure

theorem on_history (i : I) (x : U) :
    (A.state x,A.state (A.insert i x)) ∈ (A.op i).closure.graph := by
  have u := (A.op i).mem_graph (A.vector x)
  rw [A.realized] at u
  exact LinearPMap.le_graph_of_le (A.included i) u

variable [CompleteSpace H]

theorem closable (i : I) : (A.op i).IsClosable :=
  (LinearPMap.adjoint_isClosed (A.dense_domain (A.dual i))).isClosable.leIsClosable
    ((A.adjoint i).symm.le_adjoint (A.dense_domain (A.dual i)))

theorem closed_pair (i : I) :
    (A.op i).closure.IsFormalAdjoint (A.op (A.dual i)).closure :=
  Insertion.close_one (A.closable i)
    (Insertion.close_one (A.closable (A.dual i)) (A.adjoint i).symm).symm

theorem closed_symmetric {i : I} (h : A.dual i = i) :
    (A.op i).closure.IsClosed ∧ Dense ((A.op i).closure.domain : Set H) ∧
        (A.op i).closure.IsFormalAdjoint (A.op i).closure := by
  refine ⟨(A.closable i).closure_isClosed,(A.dense_domain i).mono (A.included i).1,?_⟩
  simpa only [h] using A.closed_pair i

end Family
end Spatial

end Step

#print axioms Step.Spatial.Family.on_history
#print axioms Step.Spatial.Family.closable
#print axioms Step.Spatial.Family.closed_pair
#print axioms Step.Spatial.Family.closed_symmetric

end YMCS.Torus.WilsonLoop.Time
