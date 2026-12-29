import LoopStepSpatialDomain
/-!
# Commuting spatial operators on an invariant domain and the formal adjoint pairing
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

theorem common (i j : I) :
    Function.Commute (A.action i) (A.action j) := by
  intro x
  obtain ⟨v,rfl⟩ : ∃ y, A.vector y = x := ⟨_,A.represented x⟩
  simp only [A.apply_vector,A.commute i j]

def op (i : I) : H →ₗ.[ℂ] H where
  domain := A.state.range
  toFun := A.state.range.subtype.comp (A.action i)

lemma dense_domain (i : I) : Dense ((A.op i).domain : Set H) := A.dense

theorem realized (i : I) (x : U) :
    A.op i (A.vector x) = A.state (A.insert i x) := by
  change (A.action i (A.vector x) : H) = _
  rw [A.apply_vector]
  rfl

theorem adjoint (i : I) : (A.op i).IsFormalAdjoint (A.op (A.dual i)) := by
  intro x y
  obtain ⟨v,rfl⟩ : ∃ u, A.vector u = x := ⟨_,A.represented x⟩
  obtain ⟨w,rfl⟩ : ∃ u, A.vector u = y := ⟨_,A.represented y⟩
  rw [A.realized,A.realized]
  exact A.pairing i v w

theorem symmetric {i : I} (h : A.dual i = i) : (A.op i).IsFormalAdjoint (A.op i) := by
  simpa only [h] using A.adjoint i

end Family
end Spatial

end Step

#print axioms Step.Spatial.Family.common
#print axioms Step.Spatial.Family.dense_domain
#print axioms Step.Spatial.Family.realized
#print axioms Step.Spatial.Family.adjoint
#print axioms Step.Spatial.Family.symmetric

end YMCS.Torus.WilsonLoop.Time
