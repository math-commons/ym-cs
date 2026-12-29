import LoopTimeMixedHilbert
/-!
# Contractions and isometries determined by a total family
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

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} {v : ι → E} {w : ι → F}
abbrev lc {A : Type} [AddCommMonoid A] [Module ℂ A] (v : ι → A) :=
  Finsupp.linearCombination ℂ v

lemma dense_lc (h : Dense (Submodule.span ℂ (Set.range v) : Set E)) :
    Dense (LinearMap.range (lc v) : Set E) := by
  rw [lc,Finsupp.range_linearCombination]
  exact h

theorem extend (h : Dense (Submodule.span ℂ (Set.range v) : Set E))
    (a : ∀ f, ‖lc w f‖ ≤ ‖lc v f‖) :
    ∃ M : E →L[ℂ] F, ‖M‖ ≤ 1 ∧ ∀ f, M (lc v f) = lc w f := by
  let B := lc v
  let V := LinearMap.range B
  have d : DenseRange (V.subtypeL : V → E) :=
    (dense_lc h).mono fun x e => ⟨⟨x,e⟩,rfl⟩
  have g : Function.Surjective B.rangeRestrict := by
    rintro ⟨x,b,rfl⟩
    exact ⟨b,rfl⟩
  obtain ⟨T,e⟩ := LinearMap.exists_rightInverse_of_surjective B.rangeRestrict
    (LinearMap.range_eq_top.mpr g)
  have i (x : V) : B (T x) = x.val := congrArg Subtype.val (LinearMap.congr_fun e x)
  let L := (lc w).comp T
  have p (x : V) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact (a (T x)).trans_eq (congrArg norm (i x))
  let D : V →L[ℂ] F := L.mkContinuous 1 p
  have k : ‖D‖ ≤ 1 := D.opNorm_le_bound zero_le_one p
  let M := D.extend V.subtypeL
  have q (f : ι →₀ ℂ) : M (B f) = lc w f := by
    let x : V := B.rangeRestrict f
    change D.extend V.subtypeL (V.subtypeL x) = _
    rw [D.extend_eq d isometry_subtype_coe.isUniformInducing]
    change lc w (T x) = _
    have y := a (T x - f)
    change _ ≤ ‖B _‖ at y
    rw [map_sub,map_sub,i,show x.val = B f from rfl,sub_self,norm_zero] at y
    exact sub_eq_zero.mp (norm_le_zero_iff.mp y)
  refine ⟨M,?_,q⟩
  have y := D.opNorm_extend_le (N:=1) d (fun x => by simp)
  simpa using y.trans (by simpa using k : (↑(1:ℝ≥0):ℝ)*‖D‖ ≤ 1)

omit [CompleteSpace F] in
lemma lc_inner (h : ∀ x y, ⟪w x,w y⟫_ℂ = ⟪v x,v y⟫_ℂ) (f g : ι →₀ ℂ) :
    ⟪lc w f,lc w g⟫_ℂ = ⟪lc v f,lc v g⟫_ℂ := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add x z f _ _ ih =>
    rw [map_add,map_add,inner_add_left,inner_add_left,ih]
    congr 1
    clear ih
    induction g using Finsupp.induction with
    | zero => simp
    | single_add y t g _ _ ih =>
      rw [map_add,map_add,inner_add_right,inner_add_right,ih]
      congr 1
      simp only [lc,Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,h]

theorem embed (h : Dense (Submodule.span ℂ (Set.range v) : Set E))
    (a : ∀ x y, ⟪w x,w y⟫_ℂ = ⟪v x,v y⟫_ℂ) :
    ∃ M : E →ₗᵢ[ℂ] F, ∀ x, M (v x) = w x := by
  have d (f) : ‖lc w f‖ = ‖lc v f‖ := by
    have e := congrArg Complex.re (lc_inner a f f)
    simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  obtain ⟨M,_,q⟩ := extend h (fun f => (d f).le)
  have p : (fun x => ‖M x‖) = (fun x => ‖x‖) := by
    apply Continuous.ext_on (dense_lc h) M.continuous.norm continuous_norm
    rintro _ ⟨f,rfl⟩
    exact (congrArg norm (q f)).trans (d f)
  refine ⟨⟨M.toLinearMap,fun x => congrFun p x⟩,fun x => ?_⟩
  change M (v x) = _
  simpa only [lc,Finsupp.linearCombination_single,one_smul] using q (Finsupp.single x 1)

end Mixed

#print axioms Mixed.dense_lc
#print axioms Mixed.extend
#print axioms Mixed.lc_inner
#print axioms Mixed.embed

end YMCS.Torus.WilsonLoop.Time
