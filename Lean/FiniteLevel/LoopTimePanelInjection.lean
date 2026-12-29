import LoopTimePanelRepresentation
/-!
# Identification of both sectors and the joint flow space inside the time-zero completion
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

variable (a : Motion K ψ A B χ)

variable {R : Kernel l u C}

def test : Test → Labelled := Sum.elim clover (fun w => line w.story)

theorem Kernel.cross (R : Kernel l u C) (x : Local) (y : History) :
    R.val (clover x) (line y) = ⟪a.J (χ x.source),a.I (project A.flow (A.state y))⟫_ℂ :=
  tendsto_nhds_unique_of_eventuallyEq (R.limit _ _)
    (a.boundary x y (NegligibleOffset.const (-1)))
    (Eventually.of_forall fun i => site_cross C l i x y)

include a in
lemma Kernel.cross_delayed (R : Kernel l u C) (x : Local) (w : Wire) :
    R.val (clover x) (line w.story) = ⟪ψ (.inl x),ψ (.inr w)⟫_ℂ := by
  rw [R.cross a,← a.locals,← a.wires]
  exact congrArg (fun v => ⟪a.J (χ x.source),a.I v⟫_ℂ) (project_self A.flow (w.realize A))

include a in
theorem Kernel.test_pair (R : Kernel l u C) (d : Law l μ u C Q₀ S) (x y : Test) :
    R.val (test x) (test y) = ⟪ψ x,ψ y⟫_ℂ := by
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      rw [a.joint.inner,K.locals]
      exact R.clovers d.clovers p q
    | inr q => exact R.cross_delayed a p q
  | inr p =>
    cases y with
    | inl q =>
      rw [R.hermitian,← inner_conj_symm]
      exact congrArg conj (R.cross_delayed a q p)
    | inr q =>
      rw [a.joint.inner,K.loops]
      exact R.loops d.timed p.story q.story

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ω : Labelled → H}

structure Embedding (a : Motion K ψ A B χ) (R : Kernel l u C) (ω : Labelled → H)
    extends Representation R ω where
  V : E →ₗᵢ[ℂ] H
  W : F →ₗᵢ[ℂ] H
  joint : ∀ x, V (ψ x) = ω (test x)
  lines : ∀ x, W (A.state x) = ω (line x)

theorem Representation.embeddings (b : Representation R ω) (d : Law l μ u C Q₀ S) :
    Nonempty (Embedding a R ω) := by
  obtain ⟨V,h⟩ := embed (w:=ω ∘ test) a.joint.total
    (fun x y => (b.inner _ _).trans (R.test_pair a d x y))
  obtain ⟨W,q⟩ := embed (w:=ω ∘ line) A.basis.total
    (fun x y => (b.inner _ _).trans ((R.loops d.timed x y).trans (A.basis.inner _ _).symm))
  exact ⟨b,V,W,h,q⟩

end Panel
end Mixed

#print axioms Mixed.Panel.Kernel.cross
#print axioms Mixed.Panel.Kernel.cross_delayed
#print axioms Mixed.Panel.Kernel.test_pair
#print axioms Mixed.Panel.Representation.embeddings

end YMCS.Torus.WilsonLoop.Time
