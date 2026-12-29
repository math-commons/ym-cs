import Mathlib.Analysis.InnerProductSpace.Spectrum

open Filter Finset
open scoped Topology
namespace YMCS.HighForm
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

def scale {I : Type*} [Fintype I] (v : I → ℝ) :
    EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I where
  toFun := fun x => WithLp.toLp 2 (fun i => v i * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

def applyReal (h : A.IsSymmetric) (f : ℝ → ℝ) : E →ₗ[ℝ] E :=
  let R := (h.eigenvectorBasis rfl).repr.toLinearEquiv
  R.symm.toLinearMap.comp ((scale (f ∘ h.eigenvalues rfl)).comp R.toLinearMap)

lemma read (h : A.IsSymmetric) (f : ℝ → ℝ) (x : E) (i) :
    (h.eigenvectorBasis rfl).repr (applyReal h f x) i =
      f (h.eigenvalues rfl i) * (h.eigenvectorBasis rfl).repr x i := by
  simp [applyReal,scale]

lemma on_vector (h : A.IsSymmetric) (f : ℝ → ℝ) {x : E} {u : ℝ} (hx : A x = u • x) :
    applyReal h f x = f u • x := by
  apply (h.eigenvectorBasis rfl).repr.injective
  ext i
  rw [read,map_smul,PiLp.smul_apply,smul_eq_mul]
  have e := h.eigenvectorBasis_apply_self_apply rfl x i
  rw [hx,map_smul,PiLp.smul_apply,smul_eq_mul] at e
  change u * _ = h.eigenvalues rfl i * _ at e
  by_cases z : (h.eigenvectorBasis rfl).repr x i = 0
  · simp [z]
  · rw [mul_right_cancel₀ z e]

theorem equivariant (h : A.IsSymmetric) (k : B.IsSymmetric) (f : ℝ → ℝ)
    (R : E ≃ₗᵢ[ℝ] E) (e : ∀ x, B (R x) = R (A x)) (x : E) :
    applyReal k f (R x) = R (applyReal h f x) := by
  let b := h.eigenvectorBasis rfl
  have one (i) : applyReal k f (R (b i)) = R (applyReal h f (b i)) := by
    have t : A (b i) = h.eigenvalues rfl i • b i := h.apply_eigenvectorBasis _ i
    rw [on_vector h f t,map_smul]
    exact on_vector k f (by rw [e,t,map_smul])
  rw [← b.sum_repr x]
  simp only [map_sum,map_smul,one]

def root (h : A.IsSymmetric) := applyReal h (fun r => (Real.sqrt r)⁻¹)

end
end YMCS.HighForm
