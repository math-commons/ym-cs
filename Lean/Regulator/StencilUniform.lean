import StencilBound
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stencil_uniform (f : Axis → Axis → E → ℝ)
    (h : ∀ i c, ContDiffAt ℝ 2 (f i c) 0)
    (j : ∀ i c, fderiv ℝ (f i c) 0 = 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
    ∀ (a : ℝ), 0 ≤ a → a ≤ r → ∀ (i c : Axis) (x y : E),
      ‖x‖ ≤ a → ‖y‖ ≤ a → f i c y = 0 → |f i c x| ≤ C*a*‖x-y‖ := by
  choose C r m p d using fun t : Axis × Axis => stencil_jet (f t.1 t.2) (h _ _) (j _ _)
  obtain ⟨z,_,e⟩ := exists_max_image univ C univ_nonempty
  obtain ⟨w,_,g⟩ := exists_min_image univ r univ_nonempty
  refine ⟨C z,r w,m z,p w,?_⟩
  intro a q v i c x y x₀ y₀ t
  exact (d (i,c) a q (v.trans (g _ (mem_univ _))) x y x₀ y₀ t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (e _ (mem_univ _)) q)
      (norm_nonneg _))

/-- The constants are chosen before the periods, link arrays
and number of stationary lifts. -/
theorem stencil_error (I J : Type) [Fintype I] [Fintype J]
    (f : Axis → Axis → E → ℝ) (h : ∀ i c, ContDiffAt ℝ 2 (f i c) 0)
    (j : ∀ i c, fderiv ℝ (f i c) 0 = 0) {D : ℝ} (p : 0 ≤ D) :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧
    ∀ {M : Shape} {k : ℕ+} {U : Field M} {F : Field (fine k M)} {a : ℝ},
      0 ≤ a → a ≤ r → Replacement I J U F f D a → ErrorAt U F (K*a) := by
  obtain ⟨C,r,g,b,q⟩ := stencil_uniform f h j
  let m := (Fintype.card I:ℝ)+Fintype.card J
  have n : 0 ≤ m := by unfold m; positivity
  refine ⟨C*D*m,r,by positivity,b,?_⟩
  intro M k U F a t z e i c
  obtain ⟨v,ι,w,u,l⟩ := e i c
  rw [show C*D*m*a = C*a*D*m by ring]
  refine local_to_global U F v ι w u (by positivity) ?_
  intro o
  obtain ⟨x,y,x₀,y₀,y₁,x₁,s⟩ := l o
  rw [← x₁,mul_assoc (C*a)]
  exact (q a t z i c x y x₀ y₀ y₁).trans
    (mul_le_mul_of_nonneg_left s (by positivity))

end
end YMCS.Torus.Squares
