import WSignedLimit
/-! A common absolute charge for contact, resolved and distant pairs. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
namespace Signal
open PairSum
open YMCS.Torus.WilsonLoop.Profile
open YMCS.Torus.WilsonLoop.Marked.Ball.Selection
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H) (δ w b σ : ℝ) (d : ℕ+)
    {β x α z A B C ε : ℝ} {a n N j h : ℕ}

def logCost := 8 * (|PairSum.rowFee s δ 1 w| + 1) * (|baselineLag σ| + 3)

lemma logCost_pos : 0 < logCost s δ w σ := by unfold logCost; positivity

lemma cap_scale (h : ℕ) (z : ℝ) (n a j N : ℕ) :
    cap a s δ (10*h/z*l.val^n) w σ N j =
      8*((a:ℝ)/(10*h*(l.val:ℝ)^n)) * z * zone σ N j * PairSum.rowFee s δ 1 w := by
  simp only [cap,PairSum.rowFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,
    _root_.mul_inv_rev,inv_inv,inv_one]
  ring

lemma cap_log (g : 0 < h) (e : 0 < z) (u : 0 < α) (v : j < N) :
    cap (side l h (10*α) n) s δ (10*h/z*l.val^n) w σ N j ≤
      logCost s δ w σ * α * z * (1+Real.log (zoom N j)) := by
  have t : 0 ≤ Real.log (zoom N j) := Real.log_nonneg (zoom_one v)
  have c := ratio_le l (show 0 < 10*α by positivity) g n
  have q : (side l h (10*α) n:ℝ) / (10*h*(l.val:ℝ)^n) ≤ α := by
    rw [div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ (show (0:ℝ) < h*(l.val:ℝ)^n by positivity)).mp c).trans_eq (by ring)
  have b : |zone σ N j| ≤ (|baselineLag σ|+3)*(1+Real.log (zoom N j)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*Real.log (zoom N j))]
    nlinarith only [t,mul_nonneg (abs_nonneg (baselineLag σ)) t]
  rw [cap_scale]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ 8*((side l h (10*α) n:ℝ)/(10*h*(l.val:ℝ)^n))*z)]
  refine le_trans (b := 8*α*z*((|baselineLag σ|+3)*(1+Real.log (zoom N j))) *
    (|PairSum.rowFee s δ 1 w|+1)) ?_ (by unfold logCost;exact le_of_eq (by ring))
  gcongr
  linarith

def cutoff (ρ α z : ℝ) := Real.exp (-ρ/(α*z))

lemma zoom_log {ρ : ℝ} (j₁ : j < N)
    (g : cutoff ρ α z ^2*N ≤ (j:ℝ)) :
    Real.log (zoom N j) ≤ 2*ρ/(α*z) := by
  have e : 0 < cutoff ρ α z := Real.exp_pos _
  have m : zoom N j ≤ (cutoff ρ α z ^ 2)⁻¹ := by
    rw [zoom,div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact g.trans (by linarith)
  refine (Real.log_le_log (zero_lt_one.trans_le (zoom_one j₁)) m).trans_eq ?_
  rw [Real.log_inv,Real.log_pow,cutoff,Real.log_exp]
  push_cast
  ring

#print axioms cap_log
#print axioms zoom_log

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
