import LoopStepOperatorMap
/-!
# The graph closure remains symmetric and contains every prescribed matrix element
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

lemma close_one {T S : H →ₗ.[ℂ] H} (a : T.IsClosable)
    (b : T.IsFormalAdjoint S) : T.closure.IsFormalAdjoint S := by
  intro x y
  let R : Set (H × H) := {p | ⟪p.2,(y:H)⟫ = ⟪p.1,S y⟫}
  have c : IsClosed R := isClosed_eq (continuous_snd.inner continuous_const)
                                      (continuous_fst.inner continuous_const)
  have o : (T.graph : Set (H × H)) ⊆ R := by
    intro p hp
    obtain ⟨u,rfl⟩ := T.mem_graph_iff'.mp hp
    exact b u y
  have h : ((x:H),T.closure x) ∈ T.graph.topologicalClosure := by
    rw [a.graph_closure_eq_closure_graph]
    exact T.closure.mem_graph x
  exact closure_minimal o c h

namespace Data
variable [CompleteSpace H] (D : Data U H)

theorem closed_symmetric : D.op.closure.IsFormalAdjoint D.op.closure :=
  close_one D.closable (close_one D.closable D.formal).symm

omit [CompleteSpace H] in
theorem graph_input (x : U) : (D.scale x,D.field x) ∈ D.op.closure.graph := by
  have h := D.op.mem_graph (D.embed x)
  rw [D.on_history,D.embed_value] at h
  exact LinearPMap.le_graph_of_le D.op.le_closure h

omit [CompleteSpace H] in
theorem dense_closure : Dense (D.op.closure.domain : Set H) :=
  D.dense_domain.mono D.op.le_closure.1

theorem closed : D.op.closure.IsClosed := D.closable.closure_isClosed

end Data
end Insertion
end Step

#print axioms Step.Insertion.close_one
#print axioms Step.Insertion.Data.closed_symmetric
#print axioms Step.Insertion.Data.graph_input
#print axioms Step.Insertion.Data.dense_closure
#print axioms Step.Insertion.Data.closed

end YMCS.Torus.WilsonLoop.Time
