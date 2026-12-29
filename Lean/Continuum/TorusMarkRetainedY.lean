import TorusMarkRetainedMean
/-! Logarithmic bound on all one-point functions at level zero, and explicit dependence for signed levels. -/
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

theorem target_cap (v : Tails k m α A) (u : 0 < α) (w : 0 ≤ A) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Tall m N →
      (Fintype.card (Site N × Axis):ℝ) ≤ β^4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (x : Site N) (p : Label),
        ‖target β k p x‖ ≤ β⁻¹ + β * (2*cutoff α A n (ratio N β k) β) * ratio N β k := by
  filter_upwards [uniform_error v u w,eventually_ge_atTop 1] with β z b N h d n t x p
  have e := zero_le_one.trans b
  have l := ratio_one_le e k N
  have g := cutoff_nonneg u w n l b
  have c := Y_continuous β x p
  have a := z N h d _ le_rfl n _ c fun U =>
    (Y_bound e U x p).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ b (show 1 ≤ 4*n by omega))
  have i := clipped_norm β k (mul_nonneg e (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) g))
    c (fun _ e' => retained_bound e e' x p)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add a i)

lemma zero_cost (b : 1 ≤ β) (N : Shape) (n : ℕ) (α A : ℝ) :
    β * (2*cutoff α A n (ratio N β 0) β) * ratio N β 0 =
      2*(A + ((4*n+16:ℕ):ℝ)*log β) / α := by
  have h := zero_lt_one.trans_le b
  rw [ratio_zero N h.le,cutoff,log_one,add_zero,mul_one]
  rw [div_mul_eq_div_div]
  field_simp

end YMCS.Marked.Stencil
end
