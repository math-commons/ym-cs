import RealSpectrum

open Filter Finset
open scoped Topology
namespace YMCS.HighForm
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

def Positive (A : E →ₗ[ℝ] E) := ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x

lemma positive_spectrum (h : A.IsSymmetric) (p : Positive A) (i) :
    0 < h.eigenvalues rfl i := by
  have t := p _ ((h.eigenvectorBasis rfl).orthonormal.ne_zero i)
  rw [h.apply_eigenvectorBasis,real_inner_smul_left,real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one,one_pow,mul_one] at t
  exact t

theorem square (h : A.IsSymmetric) (p : Positive A) (x : E) :
    root h (A (root h x)) = x := by
  apply (h.eigenvectorBasis rfl).repr.injective
  ext i
  rw [root,read,h.eigenvectorBasis_apply_self_apply,read]
  have s := positive_spectrum h p i
  have e := Real.sq_sqrt s.le
  change (Real.sqrt (h.eigenvalues rfl i))⁻¹ *
    (h.eigenvalues rfl i * ((Real.sqrt (h.eigenvalues rfl i))⁻¹ * _)) = _
  field_simp
  rw [e]

lemma symmetric (h : A.IsSymmetric) : (root h).IsSymmetric := by
  intro x y
  let b := h.eigenvectorBasis rfl
  rw [← b.repr.inner_map_map,← b.repr.inner_map_map x,PiLp.inner_apply,PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  dsimp only [root,b]
  rw [read,read]
  exact (real_inner_smul_left _ _ _).trans (real_inner_smul_right _ _ _).symm

/-- The same real operator that transforms covariantly takes the
quadratic Hessian exactly to the Euclidean square. -/
theorem normalize (h : A.IsSymmetric) (p : Positive A) (x : E) :
    inner ℝ (A (root h x)) (root h x) = ‖x‖^2 := by
  rw [← symmetric h _ _,square h p,real_inner_self_eq_norm_sq]

end
end YMCS.HighForm
