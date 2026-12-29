import LoopTimeMesh
/-!
# Short windings act without contact even inside a larger family of contours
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open Transfer
variable [CompleteSpace E] {I : Type} {G : Grid I} {f : Filter I} {l i : ℕ}

lemma Transfer.multiplicative (F : CommonTime.Flow E) {M : E →L[ℂ] E}
    (h : ∀ x : Transfer.support F, M x ∈ Transfer.support F) (B : E →L[ℂ] E) :
    compress F (B*M) = compress F B * compress F M := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp,compress_apply,compress_apply,
    compress_apply,mul_apply_eq_comp,project_mem _ (h x)]

lemma adjoint_product (B D : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (B*D) =
      ContinuousLinearMap.adjoint D * ContinuousLinearMap.adjoint B :=
  ContinuousLinearMap.adjoint_comp B D

namespace Model
variable (A : Model S E) (d : G.HasLimit f l S) (p : G.Spacing f)
include d p

theorem short_invariant (q : G.Short f i) (x : Transfer.support A.flow) :
    A.M i x ∈ Transfer.support A.flow := by
  have h (y : History) : A.M i (A.state (later 1 y)) ∈ Transfer.support A.flow := by
    obtain ⟨D,v⟩ := d.grows.short_steps p q l 1 y
    exact A.step_support d zero_lt_one v
  have g : ((A.flow.T 1).range : Set E) ⊆ (A.M i) ⁻¹' (Transfer.support A.flow : Set E) := by
    rintro _ ⟨u,rfl⟩
    exact A.invariant_transfer _ _ h u
  have e := closure_minimal g ((support_closed _).preimage (A.M i).continuous)
  rw [← Submodule.topologicalClosure_coe,closed_range A.flow zero_lt_one] at e
  exact e x.property

theorem short_product (q : G.Short f i) (B : E →L[ℂ] E) :
    compress A.flow (B * A.M i) = compress A.flow B * compress A.flow (A.M i) :=
  multiplicative _ (A.short_invariant d p q) B

theorem short_square (q : G.Short f i) :
    compress A.flow (A.M i ^ 2) = compress A.flow (A.M i) ^ 2 :=
  (preserves_square _ (A.adjoint i)).mpr (A.short_invariant d p q)

theorem short_commutes (q : G.Short f i) (j : ℕ) :
    Commute (compress A.flow (A.M i)) (compress A.flow (A.M j)) := by
  have e := congrArg ContinuousLinearMap.adjoint (A.short_product d p q (A.M j))
  have a : ContinuousLinearMap.adjoint (A.M i) = A.M i := A.adjoint i
  have b : ContinuousLinearMap.adjoint (A.M j) = A.M j := A.adjoint j
  rw [compress_adjoint,adjoint_product,adjoint_product,
    compress_adjoint,compress_adjoint,a,b,(A.commute i j).eq,A.short_product d p q] at e
  exact e.symm

include A in
theorem short_no_jump (h : ∀ j, G.Short f j) : NoJump S :=
  A.squares_iff.mpr fun j => A.short_square d p (h j)

theorem short_continuous (h : ∀ j, G.Short f j) (x : E) :
    Continuous (fun t => A.flow.T t x) := A.continuous_iff.mp (A.short_no_jump d p h) x

end Model

#print axioms Transfer.multiplicative
#print axioms adjoint_product
#print axioms Model.short_invariant
#print axioms Model.short_product
#print axioms Model.short_square
#print axioms Model.short_commutes
#print axioms Model.short_no_jump
#print axioms Model.short_continuous

end YMCS.Torus.WilsonLoop.Time
