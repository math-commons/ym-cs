import LoopStepOperatorClosure
/-!
# Form continuity on the weighted domain and extension to the history space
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

structure Form (U H : Type*) [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  scale : U →ₗ[ℂ] H
  injective : Function.Injective scale
  dense : DenseRange scale
  value : U → U →ₗ[ℂ] ℂ
  hermitian : ∀ x y, value x y = conj (value y x)
  bound : ∀ x, ∃ C : ℝ, ∀ y, ‖value x y‖ ≤ C * ‖scale y‖

namespace Form
variable (F : Form U H)

def point : U ≃ₗ[ℂ] F.scale.range := LinearEquiv.ofInjective F.scale F.injective

lemma dense_range : Dense (F.scale.range : Set H) := F.dense

def read (x : U) : StrongDual ℂ F.scale.range :=
  ((F.value x).comp F.point.symm.toLinearMap).mkContinuous (F.bound x).choose
    (by
      intro y
      obtain ⟨z,rfl⟩ := F.point.surjective y
      change ‖F.value x (F.point.symm (F.point z))‖ ≤ _ * ‖F.scale z‖
      rw [LinearEquiv.symm_apply_apply]
      exact (F.bound x).choose_spec z)

lemma read_point (x y : U) : F.read x (F.point y) = F.value x y := by
  change F.value x (F.point.symm (F.point y)) = _
  rw [LinearEquiv.symm_apply_apply]

def extend (x : U) : StrongDual ℂ H :=
  (F.read x).extend (Submodule.subtypeL F.scale.range)

lemma extend_point (x y : U) : F.extend x (F.scale y) = F.value x y :=
  (ContinuousLinearMap.extend_eq _ F.dense_range.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing (F.point y)).trans (F.read_point x y)

end Form
end Insertion
end Step

#print axioms Step.Insertion.Form.dense_range
#print axioms Step.Insertion.Form.read_point
#print axioms Step.Insertion.Form.extend_point

end YMCS.Torus.WilsonLoop.Time
