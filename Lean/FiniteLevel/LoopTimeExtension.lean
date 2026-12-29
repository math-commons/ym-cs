import LoopTimeSpan
/-!
# Extension of every symmetric history substitution as a self-adjoint contraction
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

variable (h : Represents S φ)
include h

lemma Represents.ext {x y : E} (p : ∀ z, ⟪x,φ z⟫_ℂ = ⟪y,φ z⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  suffices innerSL ℂ x = innerSL ℂ y from fun z => DFunLike.congr_fun this z
  apply ContinuousLinearMap.ext_on h.total
  rintro _ ⟨z,rfl⟩
  exact p _

lemma Represents.symm [CompleteSpace E] {u : History → History} (b : SymmetricOn S u)
    {M : E →L[ℂ] E} (q : ∀ x, M (φ x) = φ (u x)) : IsSelfAdjoint M := by
  change ContinuousLinearMap.adjoint M = M
  apply ContinuousLinearMap.ext_on h.total
  rintro _ ⟨x,rfl⟩
  apply h.ext
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,q,q,h.inner,h.inner,b]

theorem Represents.substitute [CompleteSpace E] (a : Euclidean S)
    {u : History → History} (b : SymmetricOn S u) :
    ∃ M : E →L[ℂ] E, ‖M‖ ≤ 1 ∧ IsSelfAdjoint M ∧ ∀ x, M (φ x) = φ (u x) := by
  let B := combine φ id
  let V := LinearMap.range B
  have d : DenseRange (V.subtypeL : V → E) := by
    have v : Dense (V : Set E) := by
      unfold V B combine
      rw [Finsupp.range_linearCombination]
      exact h.total
    exact v.mono fun x e => ⟨⟨x,e⟩,rfl⟩
  have v : Function.Surjective B.rangeRestrict := by
    rintro ⟨x,a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨T,e⟩ := LinearMap.exists_rightInverse_of_surjective B.rangeRestrict
    (LinearMap.range_eq_top.mpr v)
  have i (x : V) : B (T x) = x.val := congrArg Subtype.val (LinearMap.congr_fun e x)
  let L := (combine φ u).comp T
  have p (x : V) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact (h.contraction a b (T x)).trans_eq (congrArg norm (i x))
  let F : V →L[ℂ] E := L.mkContinuous 1 p
  have k : ‖F‖ ≤ 1 := F.opNorm_le_bound zero_le_one p
  let M := F.extend V.subtypeL
  have q (f : Formal) : M (B f) = combine φ u f := by
    let x : V := B.rangeRestrict f
    change F.extend V.subtypeL (V.subtypeL x) = _
    rw [F.extend_eq d isometry_subtype_coe.isUniformInducing]
    change combine φ u (T x) = _
    have y := h.contraction a b (T x - f)
    change _ ≤ ‖B _‖ at y
    rw [map_sub,map_sub,i,show x.val = B f from rfl,sub_self,norm_zero] at y
    exact sub_eq_zero.mp (norm_le_zero_iff.mp y)
  have acts (x) : M (φ x) = φ (u x) := by
    simpa only [B,combine,Finsupp.linearCombination_single,Function.comp_apply,id_eq,one_smul]
      using q (Finsupp.single x 1)
  refine ⟨M,?_,h.symm b acts,acts⟩
  have y := F.opNorm_extend_le (N:=1) d (fun x => by simp)
  simpa using y.trans (by simpa using k : (↑(1:ℝ≥0):ℝ)*‖F‖ ≤ 1)

#print axioms Represents.ext
#print axioms Represents.symm
#print axioms Represents.substitute

end YMCS.Torus.WilsonLoop.Time
