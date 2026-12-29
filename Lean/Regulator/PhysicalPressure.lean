import SharpEvent
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Real
variable {N M' N' : Shape} {W : Laws N} {X Y : Laws M}
    {W' : Laws N'} {X' Y' : Laws M'} {R : Shape} {I J : Laws R}
    {p : Budget} {F B w b c : ℝ}

namespace Laws

theorem split_scale (h : W.positive) (Y : Laws M) :
    log (W.scale Y) = Y.loss 1 + (log W.zE + log W.zP)/2 := by
  rw [scale_log h,reference,Real.log_sqrt (mul_nonneg h.1.le h.2.le),
    log_mul h.1.ne' h.2.ne']

end Laws

/-- Compare original, uncut traces. The third inequality is stated
without dividing by the target trace or taking its logarithm. -/
structure Pressure (W : Laws N) (W' : Laws N') (w c : ℝ) : Prop where
  pure : W'.zE ≤ W.zE ^ w
  pair : W'.zP ≤ W.zP ^ w
  secant : exp (-(7*w*c)) * ‖W.trace‖^w ≤ ‖W'.trace‖

namespace Pressure
variable (h : Pressure W W' w c)

include h in
theorem compare (z : 0 < ‖W.trace‖) (u : W.positive) (v : W'.positive)
    (e : Y'.loss 1 - w*Y.loss 1 ≤ w*b) :
    0 < ‖W'.trace‖ ∧ log (W'.scale Y'/‖W'.trace‖) ≤
      w*(log (W.scale Y/‖W.trace‖)+b+7*c) := by
  have x := mul_pos (exp_pos (-(7*w*c))) (rpow_pos_of_pos z w)
  have t := x.trans_le h.secant
  have a := log_le_log v.1 h.pure
  have d := log_le_log v.2 h.pair
  have g := log_le_log x h.secant
  rw [log_rpow u.1] at a
  rw [log_rpow u.2] at d
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos z w).ne',log_exp,log_rpow z] at g
  rw [log_div (Laws.scale_pos v _).ne' t.ne',log_div (Laws.scale_pos u _).ne' z.ne',
    Laws.split_scale u,Laws.split_scale v]
  exact ⟨t,by linarith only [a,d,g,e]⟩

include h in
theorem actual (d : Path p W X Y F I J B) (r : Grid p W X Y F)
    (t : Terminal p W I J B) (v : W'.positive) (a : 0 ≤ w)
    (e : Y'.loss 1 - w*Y.loss 1 ≤ w*b) :
    0 < ‖W'.trace‖ ∧ log (W'.scale Y'/‖W'.trace‖) ≤
      w*(log (11/7) + 2*p.R/B + b + 7*c) + (p.C/p.a)*(w*p.v)*F := by
  have u := d.calibration r t
  have k := h.compare u.1 r.positive v e
  exact ⟨k.1,by linarith only [k.2,mul_le_mul_of_nonneg_left u.2 a]⟩

end Pressure

end
end YMCS.Torus.Vacuum.Comparison
