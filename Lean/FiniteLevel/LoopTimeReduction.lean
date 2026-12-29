import LoopTimeProjection
/-!
# A strongly continuous injective positive-time transfer on the reduced Hilbert space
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

namespace Transfer
variable (A : CommonTime.Flow E)

variable [CompleteSpace E]

def compress (B : E →L[ℂ] E) : support A →L[ℂ] support A :=
  (project A).comp (B.comp (support A).subtypeL)

lemma compress_apply (B : E →L[ℂ] E) (x : support A) :
    compress A B x = project A (B x) := rfl

lemma compress_short (B : E →L[ℂ] E) : ‖compress A B‖ ≤ ‖B‖ :=
  (compress A B).opNorm_le_bound (norm_nonneg _) fun x =>
    (project_short A _).trans (B.le_opNorm (x:E))

lemma compress_adjoint (B : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (compress A B) = compress A (ContinuousLinearMap.adjoint B) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,compress_apply,compress_apply,inner_project,
    project_inner,ContinuousLinearMap.adjoint_inner_left]

lemma compress_selfadjoint {B : E →L[ℂ] E} (h : IsSelfAdjoint B) :
    IsSelfAdjoint (compress A B) :=
  (compress_adjoint A B).trans (congrArg (compress A) h)

lemma restrict_time (t : ℝ≥0) (x : support A) :
    (compress A (A.T t) x:E) = A.T t (x:E) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h|h
  · rw [← h,compress_apply,A.start,project_self]
  exact project_mem A (in_support A h x)

def reduced : CommonTime.Flow (support A) where
  T t := compress A (A.T t)
  start x := Subtype.ext ((restrict_time A 0 x).trans (A.start x))
  law s t x := by
    apply Subtype.ext
    rw [restrict_time,restrict_time,restrict_time,A.law]
  contract t x := (project_short A _).trans (A.contract t x)
  symm t x y := by
    rw [Submodule.coe_inner,Submodule.coe_inner,restrict_time,restrict_time,A.symm]

lemma reduced_apply (t : ℝ≥0) (x : support A) :
    ((reduced A).T t x : E) = A.T t (x:E) := restrict_time A t x

theorem strong (x : support A) : Continuous (fun t => (reduced A).T t x) := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def,reduced_apply]
  exact continuous_on_support A x.property

theorem injective {t : ℝ≥0} (h : 0 < t) : Function.Injective ((reduced A).T t) := by
  intro x y b
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine no_contact A ((support A).sub_mem x.property y.property) h ?_
  rw [map_sub,← reduced_apply,← reduced_apply,b,sub_self]

lemma commute_projection (t : ℝ≥0) (x : E) :
    (reduced A).T t (project A x) = project A (A.T t x) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with e|e
  · rw [← e,(reduced A).start,A.start]
  exact Subtype.ext (by rw [reduced_apply,propagate_project A e,project_mem A (in_support A e x)])

omit [CompleteSpace E] in
lemma invariant_mem {x : E} (p : CommonTime.invariant A x) : x ∈ support A :=
  (p 1) ▸ in_support A zero_lt_one x

end Transfer

#print axioms Transfer.compress_apply
#print axioms Transfer.compress_short
#print axioms Transfer.compress_adjoint
#print axioms Transfer.compress_selfadjoint
#print axioms Transfer.restrict_time
#print axioms Transfer.reduced
#print axioms Transfer.reduced_apply
#print axioms Transfer.strong
#print axioms Transfer.injective
#print axioms Transfer.commute_projection
#print axioms Transfer.invariant_mem

end YMCS.Torus.WilsonLoop.Time
