import LoopTimeExtension
/-!
# A single Euclidean flow and all bounded time-zero Wilson operators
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

lemma Euclidean.time_symmetric (a : Euclidean S) (t : ℝ≥0) : SymmetricOn S (later t) := by
  intro x y
  simpa only [later_zero,add_zero] using a.balanced t 0 x y

structure Model (S : Data) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  law : Euclidean S
  state : History → E
  basis : Represents S state
  flow : CommonTime.Flow E
  M : ℕ → E →L[ℂ] E
  shift : ∀ t x, flow.T t (state x) = state (later t x)
  insert : ∀ i x, M i (state x) = state (History.mark i x)
  short : ∀ i, ‖M i‖ ≤ 1
  adjoint : ∀ i, IsSelfAdjoint (M i)

variable [CompleteSpace E]

theorem Represents.flow (h : Represents S φ) (a : Euclidean S) :
    ∃ A : CommonTime.Flow E, ∀ t x, A.T t (φ x) = φ (later t x) := by
  choose T p q e using fun t => h.substitute a (a.time_symmetric t)
  have z : T 0 = ContinuousLinearMap.id ℂ E := by
    apply ContinuousLinearMap.ext_on h.total
    rintro _ ⟨x,rfl⟩
    rw [e,later_zero]
    rfl
  have u (s t) : T (s+t) = (T s).comp (T t) := by
    apply ContinuousLinearMap.ext_on h.total
    rintro _ ⟨x,rfl⟩
    rw [ContinuousLinearMap.comp_apply,e,e,e,later_add]
  have v (t) (x y : E) : ⟪T t x,y⟫_ℂ = ⟪x,T t y⟫_ℂ := by
    have k : ContinuousLinearMap.adjoint (T t) = T t := q t
    simpa only [k] using ContinuousLinearMap.adjoint_inner_left (T t) y x
  exact ⟨⟨T,(fun _ => by rw [z]; rfl),(fun s t x => by rw [u]; rfl),
    (fun t x => (ContinuousLinearMap.le_of_opNorm_le _ (p t) x).trans_eq (one_mul _)),v⟩,e⟩

theorem Represents.model (h : Represents S φ) (a : Euclidean S) : Nonempty (Model S E) := by
  obtain ⟨F,t⟩ := h.flow a
  choose M m q e using fun i => h.substitute a (u:=History.mark i) (a.symmetric i)
  exact ⟨⟨a,φ,h,F,M,t,e,m,q⟩⟩

theorem Euclidean.reconstruct (a : Euclidean S) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (Model S H) := by
  obtain ⟨H,g,b,d,ψ,h⟩ := a.hilbert
  exact ⟨H,g,b,d,h.model a⟩

namespace Model
variable (A : Model S E)

def vacuum := A.state empty

lemma vacuum_unit : ‖A.vacuum‖ = 1 := A.basis.vacuum A.law

lemma fixed : CommonTime.invariant A.flow A.vacuum :=
  fun t => (A.shift t empty).trans (congrArg _ (later_empty t))

theorem commute (i j : ℕ) : Commute (A.M i) (A.M j) := by
  change (A.M i).comp (A.M j) = (A.M j).comp (A.M i)
  apply ContinuousLinearMap.ext_on A.basis.total
  rintro _ ⟨x,rfl⟩
  apply A.basis.ext
  intro y
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,A.insert,A.insert,
    A.insert,A.insert,A.basis.inner,A.basis.inner,A.law.hermitian,A.law.swap,
    ← A.law.hermitian]

lemma positive (t : ℝ≥0) (x : E) : 0 ≤ ⟪x,A.flow.T t x⟫_ℂ := by
  rw [← add_halves t,A.flow.law,← A.flow.symm]
  rw [inner_self_eq_norm_sq_to_K]
  change (0:ℂ) ≤ (↑‖A.flow.T (t/2) x‖ : ℂ)^2
  rw [← Complex.ofReal_pow]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩

end Model

#print axioms Euclidean.time_symmetric
#print axioms Represents.flow
#print axioms Represents.model
#print axioms Euclidean.reconstruct
#print axioms Model.vacuum_unit
#print axioms Model.fixed
#print axioms Model.commute
#print axioms Model.positive

end YMCS.Torus.WilsonLoop.Time
