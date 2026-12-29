import PeakHodgeIdentity
/-!
# Second-moment row control pays for the divergence correction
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

lemma slice_cost (h : ℝ) (i j : Axis) (w : Uniform M) :
    whole h (sliceField i w j) ≤ whole h w := by
  rw [sliceField]
  split
  · exact le_rfl
  · simp [whole]

theorem Row.one_column (a : Row A₀ h K) (hh : 0 < h) (i : Axis) (w : Uniform M) :
    whole h (A₀ (sliceField i w)) ≤ K * whole h w := by
  obtain ⟨n,j,y,L,c,p,_,v,e⟩ := a
  rw [e]
  refine (whole_sum h _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right v (whole_pos h w)))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [whole_scale,whole_slide hh,mul_assoc]
  have u := pow_le_pow_left₀ zero_le_one (p k) 2
  refine mul_le_mul_of_nonneg_left ((slice_cost _ _ _ _).trans ?_) (abs_nonneg _)
  exact le_mul_of_one_le_left (whole_pos h w) (by simpa using u)

lemma pair_le (h : ℝ) (w v : Uniform M) : pair h w v ≤ whole h w * whole h v :=
  real_inner_le_norm _ _

lemma pair_neg_le (h : ℝ) (w v : Uniform M) : - pair h w v ≤ whole h w * whole h v :=
  (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

lemma deltaStar_norm (h : ℝ) (i : Axis) (w : Uniform M) :
    whole h (deltaStar i w) = whole h (delta i w) := by
  apply (sq_eq_sq₀ (whole_pos _ _) (whole_pos _ _)).mp
  simpa only [pair,real_inner_self_eq_norm_sq,whole] using flat_pair h i i w w

#print axioms Row.one_column
#print axioms deltaStar_norm

end YMCS.Peak.Lattice
