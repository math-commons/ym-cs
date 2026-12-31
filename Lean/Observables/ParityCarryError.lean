import ParityCarryTheorem
import ParityLinearTest
/-!
# The full nonlinear error on arbitrarily fine signed grids
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster

/-- The arrays used on this grid give a simultaneous resolution of
the direct pair and the inherited field at every step. -/
def expanded (m : ℕ+) (j : ℕ) (hL : 0 < L) (P : Controls) (g : ℝ) :=
  ∃ h : CloverRun m j hL P g, ∃ H D : Fin (h.n+1) → ℕ → ℂ,
    (∀ i, (h.A i).Common (D i) (H i)) ∧
    |scaled m j g hL - (∑ i, (H i 6 + D i 8)).im / distance L (fraction m)| ≤
      highPrice P g (distance L (fraction m))

theorem propagated_error (ht : 0 < τ) (hg : 0 < g) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∃ P : Controls,
      ∃ᶠ m in atTop, ∃ᶠ j in atTop, expanded m j hL P g := by
  obtain ⟨l,hl,u⟩ := histories ht hg
  filter_upwards [u] with L t hL
  obtain ⟨v,P,f⟩ := (t hL).exists
  refine ⟨P,(f.frequent (by omega)).mono fun m a => a.mono ?_⟩
  rintro j ⟨h⟩
  exact ⟨h,cluster_error m j hL hg h⟩

/-- Take the fine-grid limit at each fixed separation first. The
high orders, rejected configurations and terminal terms together can
be made arbitrarily small in the scaled observable. -/
theorem propagated_limit (ht : 0 < τ) (hg : 0 < g) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∃ P : Controls, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ m in atTop, ∃ᶠ j in atTop,
        ∃ h : CloverRun m j hL P g, ∃ H D : Fin (h.n+1) → ℕ → ℂ,
          (∀ i, (h.A i).Common (D i) (H i)) ∧
          |distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im -
            (∑ i, (H i 6 + D i 8)).im / distance L (fraction m)| < ε := by
  filter_upwards [propagated_error ht hg] with L v hL
  obtain ⟨P,c⟩ := v hL
  refine ⟨P,fun ε e => ?_⟩
  have t := sep_limit L
  have a : Tendsto (fun m => highPrice P g (distance L (fraction m))) atTop (𝓝 0) := by
    simpa only [highPrice,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (t.const_mul (P.high*(g/4)^2)).add ((t.pow 2).const_mul (P.rough*(g/4)^3))
  refine (c.and_eventually (a.eventually (gt_mem_nhds (half_pos e)))).mono ?_
  rintro m ⟨u,b⟩
  refine (u.and_eventually ((Metric.tendsto_nhds.mp (scaled_limit m hg hL)) _ (half_pos e))).mono ?_
  rintro j ⟨⟨h,H,D,y,w⟩,q⟩
  rw [Real.dist_eq,abs_sub_comm] at q
  exact ⟨h,H,D,y,(abs_sub_le _ _ _).trans_lt ((add_lt_add q (w.trans_lt b)).trans_eq (add_halves _))⟩

#print axioms propagated_error
#print axioms propagated_limit
end YMCS.Torus.ParityClover.Grid
end
