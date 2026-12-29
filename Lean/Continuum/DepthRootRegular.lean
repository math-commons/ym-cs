import DepthSylvester
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A real-analytic representative of the spectral inverse square root
at each positive symmetric operator, defined on the ambient operator space. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.HighForm.Depth
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {A B X Y : E →L[ℝ] E}

lemma root_local (h : Good A) :
    ∃ f : (E →L[ℝ] E) → E →L[ℝ] E, ContDiffAt ℝ ω f A ∧
      ∀ᶠ B in 𝓝 A, ∀ g : Good B, f B = invRoot g := by
  obtain ⟨L,l⟩ := sq_unit h
  have c : ContDiffAt ℝ ω sqMap (invRoot h) := contDiffAt_id.mul contDiffAt_id
  let q := c.localInverse l (by simp)
  have a : sqMap (invRoot h) = Ring.inverse A := square_inverse h
  have u : ContDiffAt ℝ ω Ring.inverse A := (analyticAt_inverse (𝕜 := ℝ) (unit h).unit).contDiffAt
  have v : ContDiffAt ℝ ω q (Ring.inverse A) := by rw [← a]; exact c.to_localInverse l (by simp)
  have b : q (Ring.inverse A) = invRoot h := by
    rw [← a]; exact c.localInverse_apply_image l (by simp)
  have m : ∀ᶠ X in 𝓝 (Ring.inverse A), sqMap (q X) = X := by
    rw [← a]
    exact (c.hasStrictFDerivAt' l (by simp)).eventually_right_inverse
  have t : Tendsto (q ∘ Ring.inverse) (𝓝 A) (𝓝 (invRoot h)) :=
    b ▸ (v.comp A u).continuousAt.tendsto
  refine ⟨q ∘ Ring.inverse,v.comp A u,?_⟩
  filter_upwards [t.eventually (positive_near (invRoot_pos h)),u.continuousAt.tendsto.eventually m]
    with B p e g using unique_positive g p e

def sym (X : E →L[ℝ] E) : E →L[ℝ] E :=
  (2:ℝ)⁻¹ • (X + ContinuousLinearMap.adjoint X)

lemma sym_impl (A : E →L[ℝ] E) : (sym A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (sym A x) y = inner ℝ x (sym A y)
  simp only [sym,smul_apply,add_apply,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

lemma sym_eq (a : Good A) : sym A = A := by
  ext x
  have k (y : E) : inner ℝ (sym A x) y = inner ℝ (A x) y := by
    have e : inner ℝ (A x) y = inner ℝ x (A y) := a.symm x y
    simp only [sym,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
      ContinuousLinearMap.adjoint_inner_left,← e]
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,k,sub_self]

lemma sym_reg (X : E →L[ℝ] E) : ContDiffAt ℝ ω sym X := by
  let T : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (contDiffAt_const (c := (2:ℝ)⁻¹)).smul (contDiffAt_id.add T.contDiff.contDiffAt)

def whiten (X : E →L[ℝ] E) : E →L[ℝ] E :=
  if h : Good (sym X) then invRoot h else 0

lemma whiten_value (h : Good A) : whiten A = invRoot h := by
  rw [whiten,sym_eq h,dif_pos h]

theorem whiten_reg (h : Good A) : ContDiffAt ℝ ω whiten A := by
  obtain ⟨f,c,k⟩ := root_local h
  have r : Tendsto sym (𝓝 A) (𝓝 A) := by simpa only [sym_eq h] using (sym_reg A).continuousAt.tendsto
  have t : ContDiffAt ℝ ω (f ∘ sym) A :=
    ContDiffAt.comp A (by rw [sym_eq h]; exact c) (sym_reg _)
  refine t.congr_of_eventuallyEq ?_
  filter_upwards [r.eventually k,r.eventually (positive_near h.pos)] with B b p
  have a : Good (sym B) := ⟨sym_impl B,p⟩
  rw [whiten,dif_pos a,Function.comp_apply,b a]

end YMCS.HighForm.Depth
end
