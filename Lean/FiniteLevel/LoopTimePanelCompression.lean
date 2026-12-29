import LoopTimePanelInjection
/-!
# The enlarged operators restrict to the full Wilson representation and project exactly onto the common sector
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Panel

open Transfer
variable {K : Combined l u C S} {ψ : Test → E}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {A : Model S F} {B : CommonTime.Flow G} {χ : StateWord → G}

variable {a : Motion K ψ A B χ}

variable {R : Kernel l u C}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ω : Labelled → H}

namespace Embedding
variable (b : Embedding a R ω)
include b

lemma local_vector (x : Local) : b.V (a.J (χ x.source)) = ω (clover x) :=
  (congrArg b.V (a.locals x)).trans (b.joint (.inl x))

lemma physical (x : Transfer.support A.flow) : b.V (a.I x) = b.W (x:F) := by
  have h : b.V.toContinuousLinearMap.comp a.I.toContinuousLinearMap =
      b.W.toContinuousLinearMap.comp (Transfer.support A.flow).subtypeL := by
    apply ContinuousLinearMap.ext_on (Wire.total A)
    rintro _ ⟨w,rfl⟩
    change b.V (a.I (w.realize A)) = b.W (A.state w.story)
    rw [a.wires,b.joint,b.lines]
    rfl
  exact DFunLike.congr_fun h x

lemma intertwine (j : ℕ) (x : F) : b.M j (b.W x) = b.W (A.M j x) := by
  have h : (b.M j).comp b.W.toContinuousLinearMap = b.W.toContinuousLinearMap.comp (A.M j) := by
    apply ContinuousLinearMap.ext_on A.basis.total
    rintro _ ⟨w,rfl⟩
    change b.M j (b.W (A.state w)) = b.W (A.M j (A.state w))
    rw [b.lines,b.toRepresentation.mark,A.insert,b.lines]
  exact DFunLike.congr_fun h x

lemma pair_test (z : Test) (x : History) :
    ⟪b.V (ψ z),b.W (A.state x)⟫_ℂ = ⟪ψ z,a.I (project A.flow (A.state x))⟫_ℂ := by
  cases z with
  | inl v =>
    rw [← a.locals,b.local_vector,b.lines,b.inner,R.cross a]
  | inr w =>
    rw [← a.wires,b.physical,b.W.inner_map_map,a.I.inner_map_map,inner_project]

variable [CompleteSpace E] [CompleteSpace H]

theorem project_W (x : F) :
    ContinuousLinearMap.adjoint b.V.toContinuousLinearMap (b.W x) =
    a.I (project A.flow x) := by
  have h : (ContinuousLinearMap.adjoint b.V.toContinuousLinearMap).comp
      b.W.toContinuousLinearMap = a.I.toContinuousLinearMap.comp (project A.flow) := by
    apply ContinuousLinearMap.ext_on A.basis.total
    rintro _ ⟨v,rfl⟩
    apply a.joint.ext
    intro y
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply]
    have t := congrArg conj (b.pair_test y v)
    rw [inner_conj_symm,inner_conj_symm] at t
    exact t
  exact DFunLike.congr_fun h x

end Embedding

end Panel
end Mixed

#print axioms Mixed.Panel.Embedding.local_vector
#print axioms Mixed.Panel.Embedding.physical
#print axioms Mixed.Panel.Embedding.intertwine
#print axioms Mixed.Panel.Embedding.pair_test
#print axioms Mixed.Panel.Embedding.project_W

end YMCS.Torus.WilsonLoop.Time
