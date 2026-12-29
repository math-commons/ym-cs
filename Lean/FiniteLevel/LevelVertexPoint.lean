import LevelVertexRow
/-!
# Reading the untrimmed physical coordinates below the available analytic radius
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
def arg (s : Scale l m H) (t : ℝ) (X : Modes l M) : Slot l M → ℝ :=
  (t / scaleHigh s) • fun i => X i.1 i.2

lemma back (s : Scale l m H) (ht : 0 < t) (X : Modes l M) :
    sourceX (s.σ * allowed s) t (arg s t X) = X := by
  have a := positive_high s
  change sourceX (scaleHigh s) t (arg s t X) = _
  rw [sourceX,arg,wave_scale,smul_smul,show scaleHigh s / t * (t / scaleHigh s) = 1
    by field_simp,one_smul]
  rfl

lemma small (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    {X : Modes l M} (h : X ∈ Comparison.Window.balls l M (δ/t)) (i : Slot l M) :
    |arg s t X i| ≤ 1 := by
  have p := positive_high s
  have k : δ ≤ scaleHigh s := by
    have y : highRadius s ≤ scaleHigh s :=
      div_le_self p.le (Real.one_le_exp (by norm_num))
    linarith
  rw [arg,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (show 0 < t/scaleHigh s by positivity)]
  have z : ‖X i.1‖ ≤ δ/t := by simpa using h i.1
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ _).trans z) (by positivity)).trans ?_
  rw [div_mul_div_comm,div_le_iff₀ (by positivity),one_mul,mul_comm t]
  exact mul_le_mul_of_nonneg_right k ht.le

#print axioms back
#print axioms small

end Vertex

end YMCS.Level.PureGuard
