import PeakLocalSquared
/-!
# Finite localized derivative estimate for a sine stability test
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

lemma band_le (χ : Site M → ℝ) (size : ∀ i, ‖F i‖ ≤ 1) (i : Axis) :
    ‖band χ F i‖ ≤ √(weight χ) := by
  apply Real.le_sqrt_of_sq_le
  rw [PiLp.norm_sq_eq_of_L2,weight]
  refine sum_le_sum fun x _ => ?_
  rw [band,cut_at,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have y := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (F i) x).trans (size i)) 2
  simpa using mul_le_mul_of_nonneg_left y (sq_nonneg (χ x))

def upper (m p h w e δ : ℝ) :=
  ((22+18*m)*p^2+5220*h^2)*w + (108+72*m)*e + 2*δ

theorem LocalEqs.upper_bound (f : LocalEqs U h F χ p) (u : Cap U h)
    (hh : 0 < h) (hm : 0 ≤ m) (size : ∀ i, ‖F i‖ ≤ 1)
    (test : -δ ≤ m * exterior h (transport U) (band χ F) + sineTerm U h (band χ F)) :
    full h (transport U) (band χ F) ≤ upper m p h (weight χ) (loss χ h F) δ := by
  have a := u.full_bound hh (band_le χ size) test
  rw [Real.sq_sqrt (weight_pos χ)] at a
  unfold upper
  linarith only [a, mul_le_mul_of_nonneg_left f.squared.1 (show 0 ≤ 1+m by positivity),
    f.squared.2]

#print axioms LocalEqs.upper_bound

end YMCS.Peak.Lattice
