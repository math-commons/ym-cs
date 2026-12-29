import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-!
# A curl inverse using transversality of the force
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open Matrix
open scoped ComplexOrder

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
variable (B : Matrix κ ι ℂ) (G : Matrix τ ι ℂ)

def gram : Matrix ι ι ℂ := Bᴴ * B + Gᴴ * G

theorem gram_kernel (v : ι → ℂ) :
    gram B G *ᵥ v = 0 ↔ B *ᵥ v = 0 ∧ G *ᵥ v = 0 := by
  unfold gram
  rw [Matrix.add_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  constructor
  · intro e
    have q := congrArg (fun w => star v ⬝ᵥ w) e
    rw [dotProduct_add, dotProduct_zero, dotProduct_mulVec, dotProduct_mulVec (star v),
      ← star_mulVec, ← star_mulVec, add_eq_zero_iff_of_nonneg
        (dotProduct_star_self_nonneg _) (dotProduct_star_self_nonneg _),
      dotProduct_star_self_eq_zero, dotProduct_star_self_eq_zero] at q
    exact q
  · rintro ⟨h,k⟩
    rw [h,k,mulVec_zero,mulVec_zero,add_zero]

variable [DecidableEq ι]

theorem gram_unit (h : ∀ v, G *ᵥ v = 0 → B *ᵥ v = 0 → v = 0) :
    IsUnit (gram B G).det := by
  rw [isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨e₁,e₂⟩ := (gram_kernel B G v).mp e
  exact hv (h v e₂ e₁)

def inverse : Matrix ι κ ℂ := (gram B G)⁻¹ * Bᴴ

variable {σ : Type*}

theorem inverse_force (h : ∀ v, G *ᵥ v = 0 → B *ᵥ v = 0 → v = 0)
    {K : Matrix κ σ ℂ} {C : Matrix ι σ ℂ} (g : G * C = 0) (f : K = B * C) :
    inverse B G * K = C := by
  have w : Bᴴ * K = gram B G * C := by
    rw [f, gram, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, g, Matrix.mul_zero, add_zero]
  rw [inverse, Matrix.mul_assoc, w, nonsing_inv_mul_cancel_left _ _ (gram_unit B G h)]

#print axioms gram_kernel
#print axioms gram_unit
#print axioms inverse_force

end YMCS.Terminal
