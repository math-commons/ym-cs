import NewtonFace
import NewtonHeat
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

theorem balanced (l : ℕ+) (v : SurfaceBound K) : BalancedTrace (observed l K) := by
  refine ⟨(eventually_gt_atTop (0:ℝ)).mono (fun _ f => observed_axis l K f),
    (eventually_gt_atTop (0:ℝ)).mono (fun _ f => observed_cycle l K f),?_⟩
  intro R X Y L a x y t
  obtain ⟨C,e,h⟩ := price_area l K v a
  refine ⟨(C*(X*Y+Y*L+X*L)+1)/R,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with F p f n i j m q r s
  have b := p (dim_floor a f q r s) n
  rw [price_source] at b
  rw [mul_div_cancel₀ _ a.ne']
  exact lt_add_of_le_of_pos ((le_abs_self _).trans (b.trans
    (mul_le_mul_of_nonneg_left (dim_price a f q r s) e.le))) zero_lt_one

lemma dim_window (a : 0 < R) (b : 0 < F) (v : bandIndex R (2*R) F i)
    (w : bandIndex R (2*R) F j) (u : bandIndex R (2*R) F m)
    (s : 8*R^3 ≤ A) : WindowSize R A F (dim m i j) := by
  refine ⟨dim_floor a b v w u,?_⟩
  rw [count_three]
  change ((Bridge.Chart.length m).val:ℝ)*(Bridge.Chart.length i).val*
    (Bridge.Chart.length j).val ≤ _
  rw [length_val (u.pos a b),length_val (v.pos a b),length_val (w.pos a b)]
  have t := mul_le_mul u.2 v.2 (Nat.cast_nonneg _) (by positivity)
  have h := mul_le_mul t w.2 (Nat.cast_nonneg _) (by positivity)
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_right s (pow_nonneg b.le 3)])

end
end YMCS.Torus.ShortTrace
