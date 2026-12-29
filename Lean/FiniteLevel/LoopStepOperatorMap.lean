import LoopStepFlexBudget
import Mathlib.Analysis.InnerProductSpace.LinearPMap
/-!
# The regularized Wilson insertion on its weighted history domain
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

structure Data (U H : Type*) [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  scale : U →ₗ[ℂ] H
  injective : Function.Injective scale
  dense : DenseRange scale
  field : U →ₗ[ℂ] H
  symmetry : ∀ x y, ⟪field x,scale y⟫ = ⟪scale x,field y⟫

namespace Data

variable (D : Data U H)

def op : H →ₗ.[ℂ] H where
  domain := D.scale.range
  toFun := D.field.comp (LinearEquiv.ofInjective D.scale D.injective).symm.toLinearMap

def embed : U ≃ₗ[ℂ] D.op.domain := LinearEquiv.ofInjective D.scale D.injective

lemma dense_domain : Dense (D.op.domain : Set H) := D.dense

lemma embed_value (x : U) : (D.embed x : H) = D.scale x := rfl

lemma on_history (x : U) : D.op (D.embed x) = D.field x := by
  change D.field (D.embed.symm (D.embed x)) = D.field x
  rw [LinearEquiv.symm_apply_apply]

lemma formal : D.op.IsFormalAdjoint D.op := by
  intro x y
  obtain ⟨u,rfl⟩ := D.embed.surjective x
  obtain ⟨v,rfl⟩ := D.embed.surjective y
  rw [on_history,on_history,embed_value,embed_value]
  exact D.symmetry u v

variable [CompleteSpace H]
theorem closable : D.op.IsClosable :=
  (LinearPMap.adjoint_isClosed D.dense_domain).isClosable.leIsClosable
    (D.formal.le_adjoint D.dense_domain)

end Data
end Insertion
end Step

#print axioms Step.Insertion.Data.dense_domain
#print axioms Step.Insertion.Data.embed_value
#print axioms Step.Insertion.Data.on_history
#print axioms Step.Insertion.Data.formal
#print axioms Step.Insertion.Data.closable

end YMCS.Torus.WilsonLoop.Time
