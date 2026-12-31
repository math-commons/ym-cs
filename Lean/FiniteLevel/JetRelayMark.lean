import JetRelayStep
/-!
# Transport of an individual mark from its stationary value
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open YMCS.Curvature.Scales

def Rule.markPrice (r : Rule p) := r.K * powerPrice p.ε 10

lemma Rule.markPrice_pos (r : Rule p) : 0 < r.markPrice :=
  mul_pos r.K_pos (powerPrice_pos p.room.scale _)

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)
variable (v : PairStep.Inherited.Resolution (w.old d))
  {u : AngleSlot w.M → ℝ}

lemma mark_pay (i : Fin 2) :
    (w.step d).w i * (powerPrice p.ε 10 / w.F^5) ≤ r.markPrice*z^3*(1/w.F) := by
  have f := w.fp
  have t := powerPrice_pos p.room.scale 10
  refine (mul_le_mul_of_nonneg_right (w.leaf_price d i)
    (by positivity : 0 ≤ powerPrice p.ε 10 / w.F^5)).trans_eq ?_
  unfold units Rule.markPrice
  field_simp

/-- Keeping the orders below ten gives a summable error as the
initial mesh tends to zero. This is an uncentered estimate. -/
theorem single_estimate (f : w.Follows d e) (b : ‖u‖ ≤ p.c) (j : Fin 2) :
    ‖e.φ j (expPoint p.t u) - d.φ j (w.lift (expPoint p.t u)) - v.markAt j 10 u‖ ≤
      r.markPrice*z^3*(1/w.F) := by
  rw [f.raw _ _ (in_patch ⟨u,b,rfl⟩),w.edge.center.read (d.regular j).2 b]
  exact (v.mark_estimate (u:=u) b j 5).trans (w.mark_pay d j)

lemma inverse_step : 1/w.F ≤ 2 * (1/w.F-1/w.β) := by
  have u : 2*w.F ≤ w.β := by
    apply le_of_mul_le_mul_left _ w.hz
    rw [mul_left_comm]
    exact r.scales w.hz w.floor
  have f := w.fp
  have y := w.prev.pos
  field_simp
  linarith

#print axioms single_estimate
#print axioms inverse_step
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
