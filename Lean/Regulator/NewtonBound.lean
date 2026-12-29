import NewtonShift
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}
variable {X Y H : ℝ}
variable {U : Family}

open Bridge.Chart ObservationGrid
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
variable {l : ℕ+} {K : ℤ} {X₀ Y₀ Z : ℕ} {M : Shape}
variable {τ γ D V : ℝ} {p : Setup l τ K} {cen : ℝ → ℕ → Vacuum.Forest.LawIndex → ℂ}
variable {w₀ : ℝ → ℕ → ℝ}

lemma base_size (a : 0 < R) (b : 0 < F) (v : bandIndex R X F i)
    (w : bandIndex R Y F j) (u : bandIndex R L F m) :
    Vacuum.Forest.count (dim m i j) ≤ L*X*Y*F^3 := by
  rw [count_three]
  change ((Bridge.Chart.length m).val:ℝ)*(Bridge.Chart.length i).val*
    (Bridge.Chart.length j).val ≤ _
  rw [length_val (u.pos a b),length_val (v.pos a b),length_val (w.pos a b)]
  have t := mul_le_mul u.2 v.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans u.2)
  have h := mul_le_mul t w.2 (Nat.cast_nonneg _) ((show (0:ℝ) ≤ m*(i:ℝ) by positivity).trans t)
  exact h.trans_eq (by ring)

theorem SmallShift.control (h : SmallShift w₀) (l : ℕ+) (v : SurfaceBound K)
    (a : 0 < R) (x : 0 < X) (y : 0 < Y) (t : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ F in atTop, ∀ n i j m, bandIndex R X F i →
      bandIndex R Y F j → bandIndex R L F m → |corrected l K w₀ F n i j m| ≤ B := by
  obtain ⟨C,e,g⟩ := price_area l K v a
  obtain ⟨H,p,q⟩ := h
  refine ⟨C*(X*Y+Y*L+X*L)+L*X*Y*H,by positivity,?_⟩
  filter_upwards [g,eventually_gt_atTop (0:ℝ),q] with F z f b n i j m r s u
  have d := z (dim_floor a f r s u) n
  rw [price_source] at d
  apply (abs_sub ..).trans
  apply add_le_add (d.trans (mul_le_mul_of_nonneg_left (dim_price a f r s u) e.le))
  rw [abs_mul,abs_of_pos (Vacuum.Forest.count_pos _)]
  apply (mul_le_mul_of_nonneg_right (base_size a f r s u) (abs_nonneg _)).trans
  rw [mul_assoc (L*X*Y),mul_comm (F^3)]
  exact mul_le_mul_of_nonneg_left (b n) (by positivity)

end
end YMCS.Torus.ShortTrace
