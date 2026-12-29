import PeakBallWhole
/-!
# Compare whole norms and ball norms, also after a translation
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

lemma whole_bound (hh : 0 < h) (ha : 0 ≤ a) (e : ∀ x, ‖w x‖ ≤ a*‖u x‖) :
    whole h w ≤ a*whole h u := by
  apply (sq_le_sq₀ (whole_pos _ _) (mul_nonneg ha (whole_pos _ _))).mp
  rw [mul_pow,whole_sq hh,whole_sq hh,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (e x) _

lemma whole_slide (hh : 0 < h) (y : Site M) (v : Uniform M) :
    whole h (slide y v) = whole h v := by
  apply (sq_eq_sq₀ (whole_pos _ _) (whole_pos _ _)).mp
  rw [whole_sq hh,whole_sq hh]
  exact congrArg (fun t => h^3*t) (Equiv.sum_comp (Equiv.addRight y) (fun x => ‖v x‖^2))

lemma whole_inside (hh : 0 < h) (o : Site M) (r : ℝ) (v : Uniform M) :
    whole h (inside (radius h o) r v) = localNorm h o r v := by
  change ‖(h*√h) • (restrictL2 (radius h o) r v)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < h*√h)]
  rfl

lemma local_global (hh : 0 < h) (e : ∀ x, radius h o x ≤ r → w x = u x) :
    localNorm h o r w ≤ whole h u := by
  rw [← whole_inside hh,← one_mul (whole h u)]
  apply whole_bound hh zero_le_one
  intro x
  rw [inside_at,one_mul]
  split
  · rw [e x ‹_›]
  · simp

#print axioms whole_bound
#print axioms whole_slide
#print axioms local_global

end YMCS.Peak.Lattice
