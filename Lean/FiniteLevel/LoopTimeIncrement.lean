import LoopTimeContinuity
/-!
# Testing the killed subspace by a squared Wilson increment between two delayed histories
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

def splitIncrement (S : Data) (x : History) (i : ℕ) (t : ℝ≥0) :=
  let m := History.mark i
  overlap S (m (m x)) (later t x) + overlap S x (later t (m (m x))) -
    2 * overlap S (m x) (later t (m x))

namespace Model
variable (A : Model S E)

lemma delayed (x : History) {s : ℝ≥0} (p : 0 < s) :
    A.state (later s x) ∈ Transfer.support A.flow := by
  rw [← A.shift]
  exact in_support _ p _

lemma overlap_limit (x y : History) :
    Tendsto (fun t => overlap S x (later t y)) (𝓝[>] 0)
      (𝓝 ⟪Transfer.project A.flow (A.state x),Transfer.project A.flow (A.state y)⟫_ℂ) := by
  simpa only [A.shift,A.basis.inner] using weak_limit A.flow (A.state x) (A.state y)

theorem increment_limit (x : History) (i : ℕ) (h : A.state x ∈ Transfer.support A.flow) :
    Tendsto (splitIncrement S x i) (𝓝[>] 0)
      (𝓝 (2 * ⟪A.M i (A.state x) - (Transfer.project A.flow (A.M i (A.state x)):E),
        A.M i (A.state x) - (Transfer.project A.flow (A.M i (A.state x)):E)⟫_ℂ)) := by
  let m := History.mark i
  have q := ((A.overlap_limit (m (m x)) x).add (A.overlap_limit x (m (m x)))).sub
    ((A.overlap_limit (m x) (m x)).const_mul 2)
  rw [← Transfer.corner,A.insert]
  rw [project_inner,inner_project,project_mem A.flow h,
    A.basis.inner,A.basis.inner,A.law.symmetric,← A.law.symmetric i x] at q
  have r := A.basis.inner (m x) (m x)
  unfold m at q r
  rw [← r,← two_mul,← mul_sub] at q
  exact q

theorem increment_zero_iff (x : History) (i : ℕ) (h : A.state x ∈ Transfer.support A.flow) :
    Tendsto (splitIncrement S x i) (𝓝[>] 0) (𝓝 0) ↔
      A.M i (A.state x) ∈ Transfer.support A.flow := by
  have v := A.increment_limit x i h
  constructor
  · intro p
    have q := tendsto_nhds_unique v p
    rw [mul_eq_zero,or_iff_right (by norm_num : (2:ℂ) ≠ 0),inner_self_eq_zero,sub_eq_zero,
      eq_comm] at q
    exact Submodule.starProjection_eq_self_iff.mp q
  intro p
  rwa [project_mem A.flow p,sub_self,inner_zero_left,mul_zero] at v

lemma invariant_transfer (i : ℕ) (t : ℝ≥0)
    (h : ∀ x : History, A.M i (A.state (later t x)) ∈ Transfer.support A.flow) :
    ∀ x : E, A.M i (A.flow.T t x) ∈ Transfer.support A.flow := by
  have p : (Submodule.span ℂ (Set.range A.state) : Set E) ⊆
      (A.M i ∘ A.flow.T t) ⁻¹' (Transfer.support A.flow : Set E) := by
    intro y u
    change A.M i (A.flow.T t y) ∈ Transfer.support A.flow
    induction u using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,rfl⟩ := hx
      rw [A.shift]
      exact h w
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hx
  exact fun x => closure_minimal p ((support_closed _).preimage
    ((A.M i).continuous.comp (A.flow.T t).continuous)) (A.basis.total x)

include A in
theorem delayed_test {s : ℝ≥0} (p : 0 < s) :
    NoJump S ↔ ∀ (i : ℕ) (x : History),
      Tendsto (splitIncrement S (later s x) i) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [A.increment_zero_iff _ _ (A.delayed _ p)]
  refine ⟨fun h _ _ => A.full_support.mp h _,fun h => A.squares_iff.mpr fun i => ?_⟩
  apply (preserves_square _ (A.adjoint i)).mpr
  intro x
  have g : ((A.flow.T s).range : Set E) ⊆ (A.M i) ⁻¹' (Transfer.support A.flow : Set E) := by
    rintro _ ⟨u,rfl⟩
    exact A.invariant_transfer _ _ (h i) u
  have e := closure_minimal g ((support_closed _).preimage (A.M i).continuous)
  rw [← Submodule.topologicalClosure_coe,closed_range A.flow p] at e
  exact e x.property

end Model

#print axioms Model.delayed
#print axioms Model.overlap_limit
#print axioms Model.increment_limit
#print axioms Model.increment_zero_iff
#print axioms Model.invariant_transfer
#print axioms Model.delayed_test

end YMCS.Torus.WilsonLoop.Time
