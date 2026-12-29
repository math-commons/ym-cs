import LoopTimeMixedSpan
/-!
# A common semigroup on the joint completion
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

open Transfer
variable {K : Combined l u C S} {ψ : Test → E}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {A : Model S F} {B : CommonTime.Flow G} {χ : StateWord → G}

section
variable (h : Realized K ψ)
include h

lemma Realized.ext {x y : E} (p : ∀ z, ⟪x,ψ z⟫_ℂ = ⟪y,ψ z⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  suffices innerSL ℂ x = innerSL ℂ y from fun z => DFunLike.congr_fun this z
  apply ContinuousLinearMap.ext_on h.total
  rintro _ ⟨z,rfl⟩
  exact p _

lemma Realized.symm [CompleteSpace E] {u : Test → Test} (b : Balanced K u)
    {M : E →L[ℂ] E} (q : ∀ x, M (ψ x) = ψ (u x)) : IsSelfAdjoint M := by
  change ContinuousLinearMap.adjoint M = M
  apply ContinuousLinearMap.ext_on h.total
  rintro _ ⟨x,rfl⟩
  apply h.ext
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,q,q,h.inner,h.inner,b]


end

variable [CompleteSpace E]

structure Motion (K : Combined l u C S) (ψ : Test → E) (A : Model S F)
    (B : CommonTime.Flow G) (χ : StateWord → G) extends Sectors K ψ A B χ where
  D : CommonTime.Flow E
  moves : ∀ t x, D.T t (ψ x) = ψ (push t x)

theorem Sectors.motion (a : Sectors K ψ A B χ) : Nonempty (Motion K ψ A B χ) := by
  choose T p q using fun t => extend a.joint.total (a.contraction t)
  have e (t x) : T t (ψ x) = ψ (push t x) := by
    simpa only [lc,Finsupp.linearCombination_single,Function.comp_apply,one_smul]
      using q t (Finsupp.single x 1)
  have z : T 0 = ContinuousLinearMap.id ℂ E := by
    apply ContinuousLinearMap.ext_on a.joint.total
    rintro _ ⟨x,rfl⟩
    rw [e,a.restart]
    rfl
  have u (s t) : T (s+t) = (T s).comp (T t) := by
    apply ContinuousLinearMap.ext_on a.joint.total
    rintro _ ⟨x,rfl⟩
    rw [ContinuousLinearMap.comp_apply,e,e,e,a.evolve_twice]
  have v (t) (x y : E) : ⟪T t x,y⟫_ℂ = ⟪x,T t y⟫_ℂ := by
    have k : ContinuousLinearMap.adjoint (T t) = T t := a.joint.symm (K.balance t) (e t)
    simpa only [k] using ContinuousLinearMap.adjoint_inner_left (T t) y x
  exact ⟨⟨a,⟨T,(fun _ => by rw [z]; rfl),(fun s t x => by rw [u]; rfl),
    (fun t x => (ContinuousLinearMap.le_of_opNorm_le _ (p t) x).trans_eq (one_mul _)),v⟩,e⟩⟩


namespace Motion
omit [CompleteSpace E]
variable (a : Motion K ψ A B χ)
include a

theorem wires_shift (t : ℝ≥0) (x : Transfer.support A.flow) :
    a.D.T t (a.I x) = a.I ((reduced A.flow).T t x) := by
  have d : (a.D.T t).comp a.I.toContinuousLinearMap =
      a.I.toContinuousLinearMap.comp ((reduced A.flow).T t) := by
    apply ContinuousLinearMap.ext_on (Wire.total A)
    rintro _ ⟨w,rfl⟩
    change a.D.T t (a.I _) = a.I _
    rw [a.wires,a.moves,a.toSectors.evolution_wire]
    rfl
  exact DFunLike.congr_fun d x

theorem local_shift (t : ℝ≥0) (x : G) : a.D.T t (a.J x) = a.J (B.T t x) := by
  have d : (a.D.T t).comp a.J.toContinuousLinearMap =
      a.J.toContinuousLinearMap.comp (B.T t) := by
    apply ContinuousLinearMap.ext_on (Local.total a.clovers.products)
    rintro _ ⟨w,rfl⟩
    change a.D.T t (a.J _) = a.J _
    rw [a.locals,a.moves,a.toSectors.evolution_local]
    rfl
  exact DFunLike.congr_fun d x

end Motion

end Mixed

#print axioms Mixed.Realized.ext
#print axioms Mixed.Realized.symm
#print axioms Mixed.Sectors.motion
#print axioms Mixed.Motion.wires_shift
#print axioms Mixed.Motion.local_shift

end YMCS.Torus.WilsonLoop.Time
