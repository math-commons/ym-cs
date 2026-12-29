import GaugeScale
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

open Real

/-- The aspect-ratio independent rate of Chapter 4. Here u bounds
the *operator distance* of each face to 1, and n is any positive
lower bound on the three periods. -/
theorem gauge_rate :
    ∃ K : ℝ, 0 < K ∧ ∀ M : Shape, ∀ n : ℕ, 0 < n → Tall n M →
      ∀ u : ℝ, 0 ≤ u → ∀ V : Field M, (∀ x i j, op.d (face V x i j) 1 ≤ u) →
        ∃ g, Small (K*(√u + 1/(n:ℝ))) (rotate g V) := by
  obtain ⟨η,C,e,c,q⟩ := small_gauge
  let s := min η 1
  have p : 0 < s := by unfold s; positivity
  refine ⟨(2*C+3)*(8+1/s),by positivity,?_⟩
  intro M n j a u d V v
  have f : flat (u^2/2) V := by
    intro x i j
    have l := pow_le_pow_left₀ (norm_nonneg _) (v x i j) 2
    change ‖(face V x i j).val-1‖^2 ≤ _ at l
    rw [wilson_norm] at l
    unfold defect
    linarith only [l]
  have z : 0 < (n:ℝ) := by exact_mod_cast j
  let t := (8+1/s)*(√u+1/(n:ℝ))
  have y : 0 < t := by unfold t; positivity
  rw [mul_assoc]
  change ∃ g, Small ((2*C+3)*t) (rotate g V)
  by_cases w : t ≤ 1
  · obtain ⟨h,i,b,l⟩ := resolution y w
    have m : 8/(n:ℝ) ≤ t := by
      unfold t
      rw [show 8/(n:ℝ) = 8*(1/n) by ring]
      exact mul_le_mul (by linarith [show 0 < 1/s by positivity])
        (le_add_of_nonneg_left (sqrt_nonneg _)) (by positivity) (by positivity)
    have k : √u/s ≤ t := by
      unfold t
      rw [show √u/s = (1/s)*√u by ring]
      exact mul_le_mul (le_add_of_nonneg_left (by norm_num))
        (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
    obtain ⟨g,r⟩ := q h i M (fun i => (fit_period z m b).trans (a i)) _
      (fit_flat p (min_le_right _ _) (min_le_left _ _) k b d) V f
    refine ⟨g,small_mono r ?_⟩
    have o : 0 < (h:ℝ) := by exact_mod_cast i
    rw [div_le_iff₀ o]
    linarith only [mul_le_mul_of_nonneg_left l c.le,mul_pos y o]
  · exact any_frame (by nlinarith only [not_le.mp w,mul_pos c y] :
      2 < (2*C+3)*t) V f

end
end YMCS.Torus.GaugeCover
