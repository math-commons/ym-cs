import PeakHodgeBackward
/-!
# The ordinary divergence follows from the noncommutative cube
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}
variable {k₀ : List (Tap Axis)} {paths : Axis → List (Tap Axis)}

theorem LinkCap.forward (f : LinkCap U h b) (hh : 0 < h) (hb : 0 ≤ b)
    (size : ∀ i, ‖F i‖ ≤ 1) (i : Axis) :
    ‖h • diff h (direct U i) (F i) - delta i (F i)‖ ≤ 2*(b*h) := by
  have e := (f.step_error hh hb i (F i)).trans
    (mul_le_of_le_one_right (by positivity) (size _))
  rw [blank_at] at e
  rw [diff_eq,D,smul_inv_smul₀ hh.ne']
  change ‖direct U i (F i) - F i - (slide (Prediction.d M i) (F i)-F i)‖ ≤ _
  rw [sub_sub_sub_cancel_right]
  exact e

theorem LinkCap.channel_le (f : LinkCap U h b) (hh : 0 < h) (hb : 0 ≤ b)
    (u : Cap U h) (small : h ≤ 1) :
    ‖channel (dual U h)‖ ≤ (6*b+6)*h := by
  have l : ‖h • bianchi h (direct U) (dual U h) - channel (dual U h)‖ ≤ 6*b*h := by
    rw [bianchi,channel,smul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
      f.forward hh hb (u.dual_le hh) i).trans_eq ?_)
    simp [Axis]
    ring
  have a := mul_le_mul_of_nonneg_left (u.bianchi_le hh) hh.le
  have y := norm_le_norm_sub_add (channel (dual U h)) (h • bianchi h (direct U) (dual U h))
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at y
  linarith only [y,l,a,mul_le_mul_of_nonneg_left small hh.le]

#print axioms LinkCap.channel_le

end YMCS.Peak.Lattice
