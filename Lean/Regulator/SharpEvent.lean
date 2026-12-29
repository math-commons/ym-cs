import ProductProbability
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Real
variable {N : Shape} {W : Laws N} {X Y : Laws M} {f : Test M}
    {A T θ : ℝ} {y : Field M → ℝ}

namespace LocalTilt

/-- Both probabilities are those of the unrestricted histories.
There is no lower bound on either probability. -/
theorem sharp (h : LocalTilt Y f A θ y) (w : W.positive)
    (r : Run W X Y) (g : W.good) (t : Tilt W Y T y)
    (b : 0 ≤ θ) (u : θ ≤ 1) :
    f.variation Y / W.scale Y ≤ exp (A + θ*T) * (f.product W X)^((1-θ)/2) := by
  have k := r.pairs g
  by_cases a : 0 < f.product W X
  · have e : √(f.product W X) ≤ exp (- (-(log (f.product W X)/2))) := by
      rw [neg_neg,← Real.log_sqrt a.le,exp_log (sqrt_pos_of_pos a)]
    refine (h.gain w r g t b u e).trans_eq ?_
    rw [Real.rpow_def_of_pos a,← exp_add]
    congr 1
    ring
  have z := (f.monotone w k.2 k.1).trans (le_of_not_gt a)
  have j := (sq_nonneg _).trans ((f.cauchy w k.1).trans (f.monotone w k.2 k.1))
  exact (div_nonpos_of_nonpos_of_nonneg (f.vanishes w k.1 z)
    (Laws.scale_pos w Y).le).trans (mul_nonneg (exp_pos _).le (rpow_nonneg j _))

theorem transfer (h : LocalTilt Y f A θ y) (w : W.positive)
    (r : Run W X Y) (g : W.good) (t : Tilt W Y T y)
    (b : 0 ≤ θ) (u : θ ≤ 1) (z : 0 < ‖W.trace‖) {J : ℝ}
    (v : log (W.scale Y/‖W.trace‖) + (A+θ*T) ≤ J) :
    f.variation Y / ‖W.trace‖ ≤ exp J * (f.product W X)^((1-θ)/2) := by
  have e := Laws.scale_pos w Y
  have m := div_pos e z
  have k := r.pairs g
  have j := (sq_nonneg _).trans ((f.cauchy w k.1).trans (f.monotone w k.2 k.1))
  calc
    _ = W.scale Y / ‖W.trace‖ * (f.variation Y / W.scale Y) := by field_simp
    _ ≤ W.scale Y / ‖W.trace‖ * (exp (A + θ*T) * (f.product W X)^((1-θ)/2)) :=
      mul_le_mul_of_nonneg_left (h.sharp w r g t b u) m.le
    _ ≤ _ := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg j _)
      simpa only [exp_add,exp_log m] using exp_le_exp.mpr v

end LocalTilt

end
end YMCS.Torus.Vacuum.Comparison
