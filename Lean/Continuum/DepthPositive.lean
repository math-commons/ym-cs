import Whitened
import DepthTogether
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.HighForm.Depth
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {A B X Y : E →L[ℝ] E}

structure Good (A : E →L[ℝ] E) : Prop where
  symm : A.toLinearMap.IsSymmetric
  pos : Positive A.toLinearMap

def invRoot (h : Good A) : E →L[ℝ] E := (root h.symm).toContinuousLinearMap

lemma invRoot_pos (h : Good A) : Positive (invRoot h).toLinearMap := by
  intro x hx
  let b := h.symm.eigenvectorBasis rfl
  have r : ∃ i, b.repr x i ≠ 0 := by
    by_contra! t
    exact hx (b.repr.injective (by rw [map_zero]; ext i; exact t i))
  obtain ⟨j,u⟩ := r
  change 0 < inner ℝ (root h.symm x) x
  rw [← b.repr.inner_map_map,PiLp.inner_apply]
  have e (i) : inner ℝ (b.repr (root h.symm x) i) (b.repr x i) =
      (Real.sqrt (h.symm.eigenvalues rfl i))⁻¹ * (b.repr x i)^2 := by
    dsimp only [b,root]
    rw [read,Real.inner_apply]
    ring
  simp_rw [e]
  exact sum_pos' (fun _ _ => by positivity)
    ⟨j,mem_univ _,mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (positive_spectrum h.symm h.pos j)))
      (sq_pos_of_ne_zero u)⟩

lemma positive_near (h : Positive X.toLinearMap) :
    ∀ᶠ Y : E →L[ℝ] E in 𝓝 X, Positive Y.toLinearMap := by
  have c : Continuous (fun p : (E →L[ℝ] E) × E => inner ℝ (p.1 p.2) p.2) := by fun_prop
  have v : ∀ᶠ Y in 𝓝 X, ∀ x ∈ Metric.sphere (0:E) 1, 0 < inner ℝ (Y x) x := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro y hy
    have w : y ≠ 0 := by rintro rfl; simp at hy
    exact (c.tendsto (X,y)).eventually (lt_mem_nhds (h _ w))
  filter_upwards [v] with Y b x hx
  have u := norm_pos_iff.mpr hx
  have q := b (‖x‖⁻¹ • x) (by simp [norm_smul,u.ne'])
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at q
  exact pos_of_mul_pos_right (pos_of_mul_pos_right q (by positivity)) (by positivity)

omit [FiniteDimensional ℝ E] in
lemma no_negative (h : Positive X.toLinearMap) {x : E} {u : ℝ} (p : 0 < u)
    (e : X x + u • x = 0) : x = 0 := by
  by_contra hx
  have a : X x = -(u • x) := eq_neg_of_add_eq_zero_left e
  have b : 0 < inner ℝ (X x) x := h x hx
  rw [a,inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at b
  exact (not_lt_of_ge (neg_nonpos.mpr (by positivity))) b

lemma root_eigen (h : Good A) (i) :
    invRoot h (h.symm.eigenvectorBasis rfl i) =
      (Real.sqrt (h.symm.eigenvalues rfl i))⁻¹ • (h.symm.eigenvectorBasis rfl i) :=
  on_vector h.symm _ (h.symm.apply_eigenvectorBasis rfl i)

lemma root_mul (h : Good A) : invRoot h * invRoot h * A = 1 := by
  have e (i) : (invRoot h * invRoot h * A) (h.symm.eigenvectorBasis rfl i) =
      h.symm.eigenvectorBasis rfl i := by
    let b := h.symm.eigenvectorBasis rfl i
    change invRoot h (invRoot h (A.toLinearMap b)) = b
    unfold b
    rw [h.symm.apply_eigenvectorBasis,map_smul,map_smul,root_eigen,map_smul,root_eigen,
      smul_smul,smul_smul,mul_assoc,← sq,inv_pow,Real.sq_sqrt (positive_spectrum h.symm h.pos i).le]
    change (h.symm.eigenvalues rfl i * (h.symm.eigenvalues rfl i)⁻¹) • b = b
    rw [mul_inv_cancel₀ (positive_spectrum h.symm h.pos i).ne',one_smul]
  ext x
  rw [← (h.symm.eigenvectorBasis rfl).sum_repr x]
  simp only [map_sum,map_smul,e,one_apply_eq_self]

end YMCS.HighForm.Depth
end
