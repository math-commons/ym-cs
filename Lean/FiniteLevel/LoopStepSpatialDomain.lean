import LoopStepOperatorClosure
/-!
# Polynomial boundary insertions descend to one common history space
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


structure Family (I U H : Type*) [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  state : U →ₗ[ℂ] H
  dense : DenseRange state
  insert : I → U →ₗ[ℂ] U
  dual : I → I
  pairing : ∀ i x y, ⟪state (insert i x),state y⟫ = ⟪state x,state (insert (dual i) y)⟫
  commute : ∀ i j x, insert i (insert j x) = insert j (insert i x)

namespace Family
variable (A : Family I U H)

theorem null (i : I) {x : U} (a : A.state x = 0) : A.state (A.insert i x) = 0 := by
  have k := A.pairing i x (A.insert i x)
  rw [a,inner_zero_left] at k
  exact inner_self_eq_zero.mp k

lemma compatible (i : I) {x y : U} (a : A.state x = A.state y) :
    A.state (A.insert i x) = A.state (A.insert i y) := by
  simpa [sub_eq_zero] using A.null i (x:=x-y) (by simp [a])

def vector : U →ₗ[ℂ] A.state.range := A.state.rangeRestrict
def choose (x : A.state.range) : U := x.property.choose

lemma rep (x : A.state.range) : A.state (A.choose x) = x := x.property.choose_spec

lemma represented (x : A.state.range) : A.vector (A.choose x) = x :=
  Subtype.ext (A.rep x)

def action (i : I) : A.state.range →ₗ[ℂ] A.state.range where
  toFun x := A.vector (A.insert i (A.choose x))
  map_add' x y := by
    refine Subtype.ext ?_
    rw [← map_add,← map_add]
    exact A.compatible i (by simp [A.rep])
  map_smul' c x := by
    rw [RingHom.id_apply,← map_smul,← map_smul]
    exact Subtype.ext (A.compatible i (by simp [A.rep]))

theorem apply_vector (i : I) (x : U) :
    A.action i (A.vector x) = A.vector (A.insert i x) :=
  Subtype.ext (A.compatible i (A.rep _))

end Family
end Spatial

end Step

#print axioms Step.Spatial.Family.null
#print axioms Step.Spatial.Family.compatible
#print axioms Step.Spatial.Family.rep
#print axioms Step.Spatial.Family.represented
#print axioms Step.Spatial.Family.apply_vector

end YMCS.Torus.WilsonLoop.Time
