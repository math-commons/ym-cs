import SignedFiveFiveLimits
/-! The five replicas each retain arbitrarily many true blocking layers. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open MarkFlow
theorem five_growth (p : 0 < τ) (v : 0 < s) (w : 1 < o.val) (a : 0 < θ)
    (b : θ < 1) (e : Five.lines t x y) :
    Tendsto (fun d => countDepth o τ o.val θ (Five.enlarge t x y (testGrid o θ s d))) atTop atTop := by
  have z (r : ℝ) (h : ((Five.factor r).val:ℝ) = r) : 0 < r := by
    rw [← h]
    positivity
  have l := cell_live (mul_pos (z _ e.1) v) (mul_pos (z _ e.2.1) v) (mul_pos (z _ e.2.2) v)
  have u : Tendsto (fun d => Five.enlarge t x y (testGrid o θ s d)) atTop
      (aligned o θ (cell (t*s) (x*s) (y*s))) := by
    refine tendsto_inf.mpr ⟨(e.follow 1 s).comp (rung_grid_limit w a.le b (cell_live v v v)),
      tendsto_principal.mpr (.of_forall fun d i => ?_)⟩
    exact dvd_mul_of_dvd_right (rung_divides o θ (cell s s s) d i) (Five.copies t x y i).val
  exact (measured_depths p w a b l).2.1.comp u

end YMCS.Marked.Shell.LocalPhase
end
