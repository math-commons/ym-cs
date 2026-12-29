import TorusMarkRetainedY
/-! All intrinsic product integrands on the retained domain, with explicit constants at level zero. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open Real
variable {A B : ℝ}

theorem retained_local (v : Tails 0 m α A) (u : 0 < α) (w : 0 ≤ A) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Tall m N →
      (Fintype.card (Site N × Axis):ℝ) ≤ β^4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (a : ℝ), 0 < a → ∀ (x : Fin n → Site N) (p : Fin n → Label)
      (U : Field N), U ∉ outside N (cutoff α A n 1 β) →
        ‖∏ i, localQ a β 0 (p i) (x i) U‖ ≤
          ((β⁻¹ + 4*(A + ((4*n+16:ℕ):ℝ)*log β) / α) / a^3)^n := by
  filter_upwards [target_cap v u w,eventually_ge_atTop 1] with β z b N h d n t a q x p U c
  have e := zero_le_one.trans b
  have y := zero_cost b N n α A
  rw [ratio_zero N e,mul_one] at y
  rw [norm_prod]
  conv_rhs => arg 2; rw [← Fintype.card_fin n,← card_univ]
  rw [← prod_const]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  have f := z N h d n t (x i) (p i)
  rw [ratio_zero N e,mul_one,y] at f
  have g := retained_bound e c (x i) (p i)
  rw [y] at g
  rw [localQ,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.le]
  exact div_le_div_of_nonneg_right (((norm_sub_le _ _).trans (add_le_add g f)).trans_eq (by ring)) (by positivity)

end YMCS.Marked.Stencil
end
