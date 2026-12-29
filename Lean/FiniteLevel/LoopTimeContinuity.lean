import LoopTimeJump
/-!
# An exact Wilson criterion for continuity of the unreduced dynamics at time zero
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
variable [CompleteSpace E]

def NoJump (S : Data) : Prop :=
  ∀ x : History, ContinuousAt (fun t => overlap S x (later t x)) 0

namespace Model
variable (A : Model S E)

lemma contact_limit (x : History) :
    Tendsto (fun t => (overlap S x x).re - (overlap S x (later t x)).re)
      (𝓝[>] 0) (𝓝 (‖A.state x - (Transfer.project A.flow (A.state x):E)‖^2)) := by
  have w := (Complex.continuous_re.tendsto _).comp (weak_limit A.flow (A.state x) (A.state x))
  have h := tendsto_const_nhds (x:=(⟪A.state x,A.state x⟫_ℂ).re) (f:=𝓝[>] (0:ℝ≥0))
  rw [← contact_weight]
  simp only [← A.basis.inner,← A.shift]
  simpa only [Function.comp_apply,← RCLike.re_to_complex,inner_self_eq_norm_sq] using h.sub w

lemma single_limit (i : ℕ) :
    Tendsto (fun t : ℝ≥0 => S [(0,i),(t,i)]) (𝓝[>] 0)
      (𝓝 (‖Transfer.project A.flow (A.M i A.vacuum)‖^2 : ℝ)) := by
  have v := weak_limit A.flow (A.M i A.vacuum) (A.M i A.vacuum)
  simp only [A.two_point,inner_self_eq_norm_sq_to_K] at v
  rw [Complex.ofReal_pow]
  exact v

theorem support_iff : NoJump S ↔ ∀ x : History, A.state x ∈ Transfer.support A.flow := by
  constructor
  · intro h x
    have k := (h x).continuousWithinAt (s:=Set.Ioi (0:ℝ≥0))
    have y := (tendsto_const_nhds (x:=(overlap S x x).re)).sub
      ((Complex.continuous_re.tendsto _).comp k.tendsto)
    have e := tendsto_nhds_unique (A.contact_limit x) y
    rw [later_zero,sub_self,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,eq_comm] at e
    exact Submodule.starProjection_eq_self_iff.mp e
  intro h x
  have u : Continuous (fun t => ⟪A.state x,A.flow.T t (A.state x)⟫_ℂ) :=
    continuous_const.inner (continuous_on_support A.flow (h x))
  simpa only [A.shift,A.basis.inner] using u.continuousAt (x:=0)

lemma full_support : NoJump S ↔ ∀ x : E, x ∈ Transfer.support A.flow := by
  rw [A.support_iff]
  refine ⟨fun h x => ?_,fun h x => h _⟩
  have q : Submodule.span ℂ (Set.range A.state) ≤ Transfer.support A.flow :=
    Submodule.span_le.mpr (by rintro _ ⟨y,rfl⟩; exact h y)
  exact closure_minimal q (support_closed A.flow) (A.basis.total x)

theorem continuous_iff : NoJump S ↔ ∀ x : E, Continuous (fun t => A.flow.T t x) := by
  rw [A.full_support]
  exact ⟨fun h x => continuous_on_support _ (h x),
    fun h x => (at_zero_iff _ _).mp (h x).continuousAt⟩

theorem squares_iff : NoJump S ↔ ∀ i,
    compress A.flow (A.M i ^ 2) = compress A.flow (A.M i) ^ 2 := by
  simp_rw [preserves_square A.flow (A.adjoint _)]
  refine ⟨fun h _ _ => A.full_support.mp h _,fun h => A.full_support.mpr fun x => ?_⟩
  have p (v : Sequence) : A.run v ∈ Transfer.support A.flow := by
    induction v with
    | nil => exact invariant_mem _ A.fixed
    | cons s v ih =>
      obtain ⟨t,i⟩ := s
      rw [run]
      rcases (show 0 ≤ t from bot_le).eq_or_lt with e|e
      · rw [← e,A.flow.start]
        exact h i ⟨_,ih⟩
      exact in_support _ e _
  have q : Submodule.span ℂ (Set.range A.run) ≤ Transfer.support A.flow :=
    Submodule.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact p v)
  exact closure_minimal q (support_closed A.flow) (A.cyclic x)

end Model

#print axioms Model.contact_limit
#print axioms Model.single_limit
#print axioms Model.support_iff
#print axioms Model.full_support
#print axioms Model.continuous_iff
#print axioms Model.squares_iff

end YMCS.Torus.WilsonLoop.Time
