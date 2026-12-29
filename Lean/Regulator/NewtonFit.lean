import NewtonBound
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

theorem SmallShift.balanced (h : SmallShift w₀) (l : ℕ+) (v : SurfaceBound K) :
    BalancedTrace (corrected l K w₀) := by
  refine ⟨(eventually_gt_atTop (0:ℝ)).mono (fun _ f => corrected_axis l K f w₀),
    (eventually_gt_atTop (0:ℝ)).mono (fun _ f => corrected_cycle l K f w₀),?_⟩
  intro R X Y L a x y t
  obtain ⟨B,e,g⟩ := h.control l v a x y t
  refine ⟨(B+1)/R,by positivity,?_⟩
  filter_upwards [g] with F f n i j m r s u
  rw [mul_div_cancel₀ _ a.ne']
  exact lt_add_of_le_of_pos ((le_abs_self _).trans (f n i j m r s u)) zero_lt_one

end
end YMCS.Torus.ShortTrace
