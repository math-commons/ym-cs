import WilsonSpaceSplitGraph
/-!
# Projection controls a pair by the product of the two lost norms
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked



variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    {J : E →ₗᵢ[ℂ] A} {x y : A} {a b : E} {γ δ : ℝ}


structure Shadow (J : E →ₗᵢ[ℂ] A) (x : A) (a : E) (γ : ℝ) : Prop where
  pair : ∀ v : E, ⟪J v,x⟫_ℂ = ⟪v,a⟫_ℂ
  nonneg : 0 ≤ γ
  balance : ‖a‖ ^ 2 + γ ^ 2 = ‖x‖ ^ 2

theorem Shadow.norm (h : Shadow J x a γ) : ‖x-J a‖ = γ := by
  have n := h.pair a
  apply (sq_eq_sq₀ (norm_nonneg _) h.nonneg).mp
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),n,inner_self_eq_norm_sq,LinearIsometry.norm_map]
  linarith only [h.balance]

theorem Shadow.distance (h : Shadow J x a γ) (j : Shadow J y b δ) :
    dist ⟪y,x⟫_ℂ ⟪b,a⟫_ℂ ≤ δ * γ := by
  have q : ⟪y,J a⟫_ℂ = ⟪b,a⟫_ℂ := by
    rw [← inner_conj_symm,j.pair,inner_conj_symm]
  have t := norm_inner_le_norm (𝕜:=ℂ) (y-J b) (x-J a)
  rw [h.norm,j.norm,inner_sub_left,inner_sub_right,inner_sub_right,h.pair,
    LinearIsometry.inner_map_map,sub_self,sub_zero,q] at t
  rw [dist_eq_norm]
  exact t

#print axioms Shadow.norm
#print axioms Shadow.distance
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
