import LoopStepOperatorReal
/-!
# Obstruction to an unweighted point operator from failure of the spectral range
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

theorem representable (S : H →ₗ[ℂ] H)
    (h : ∀ u v, ⟪S u,v⟫ = ⟪u,S v⟫) (x : U) :
    (∃ z : H, ∀ y, ⟪z,S (F.scale y)⟫ = F.value x y) ↔ F.image x ∈ S.range := by
  constructor
  · rintro ⟨z,a⟩
    exact ⟨z, F.unique fun y => (h z _).trans (a y)⟩
  · rintro ⟨z,a⟩
    exact ⟨z,fun y => by rw [← h,a,F.pairing]⟩

theorem no_vector {S : H →ₗ[ℂ] H}
    (h : ∀ u v, ⟪S u,v⟫ = ⟪u,S v⟫) {x : U} (b : F.image x ∉ S.range) :
    ¬ ∃ z : H, ∀ y, ⟪S (F.scale y),z⟫ = F.value y x := by
  rintro ⟨z,a⟩
  apply b
  apply (F.representable S h x).mp
  refine ⟨z,fun y => ?_⟩
  rw [← inner_conj_symm,a,← F.hermitian]

theorem nonzero {S : H →ₗ[ℂ] H} {x : U} (b : F.image x ∉ S.range) :
    F.data.op (F.data.embed x) ≠ 0 := by
  rw [Data.on_history]
  intro e
  apply b
  change F.image x = 0 at e
  rw [e]
  exact S.range.zero_mem

end Form
end Insertion
end Step

#print axioms Step.Insertion.Form.representable
#print axioms Step.Insertion.Form.no_vector
#print axioms Step.Insertion.Form.nonzero

end YMCS.Torus.WilsonLoop.Time
