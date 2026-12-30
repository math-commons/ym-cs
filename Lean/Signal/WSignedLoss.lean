import WSignedDistances
import WSignedRatio
/-! A local exit exponent chosen after the terminal cube and the trial strength. -/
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

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {τ η ρ : ℝ} {k : ℤ} (P : YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.Setup l τ k)

def localPower (l : ℕ+) (η : ℝ) (h : ℕ) (α ρ : ℝ) :=
  lossRate l η * (10*h) * α / (4*ρ)

lemma localPower_pos (l : ℕ+) (g : 0 < η) (y : 0 < h) (u : 0 < α) (p : 0 < ρ) :
    0 < localPower l η h α ρ := by
  have := loss_positive l g
  unfold localPower
  positivity

lemma priced_exit {θ : ℝ} (e : 0 < z) (t : 0 ≤ θ) (j₁ : j < N)
    (g : cutoff ρ α z ^2*N ≤ (j:ℝ))
    (r : θ = localPower l η h α ρ) (u : 0 < α) (p : 0 < ρ) :
    4 * (Real.exp θ * zoom N j ^ θ + 3) * exitPrice P H η (10*h/z) ≤
    4 * unitPrice P H * (Real.exp θ * Real.exp (-(lossRate l η * (10*h)/2)/z)
      + 3*Real.exp (-(lossRate l η * (10*h))/z)) := by
  have a := (zero_lt_one.trans_le (zoom_one j₁))
  have c : zoom N j ^ θ * Real.exp (-(lossRate l η * (10*h/z))) ≤
      Real.exp (-(lossRate l η * (10*h)/2)/z) := by
    rw [Real.rpow_def_of_pos a,← Real.exp_add,Real.exp_le_exp]
    refine (add_le_add (mul_le_mul_of_nonneg_right (zoom_log j₁ g) t) le_rfl).trans_eq ?_
    rw [r,localPower]
    field_simp
    ring
  have q : 0 < unitPrice P H := Real.exp_pos _
  unfold exitPrice
  rw [← mul_div_assoc] at c ⊢
  simp only [neg_div] at c ⊢
  linarith only [mul_le_mul_of_nonneg_left c (mul_pos q (Real.exp_pos θ)).le]

lemma exit_late (g : 0 < η) (y : 0 < h) (u : 0 < α) (p : 0 < ρ)
    (m : 0 < ε) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ N j : ℕ, j < N → cutoff ρ α z ^2*N ≤ (j:ℝ) →
      4 * (Real.exp (localPower l η h α ρ) * zoom N j ^ localPower l η h α ρ + 3) *
      exitPrice P H η (10*h/z) ≤ ε := by
  have a : 0 < lossRate l η * (10*h) := mul_pos (loss_positive l g) (by positivity)
  have t := (((limit_small (half_pos a)).const_mul (Real.exp (localPower l η h α ρ))).add
    ((limit_small a).const_mul 3)).const_mul (4*unitPrice P H)
  simp only [mul_zero,add_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds m),self_mem_nhdsWithin]
    with z h₀ z₀
  intro N j j₀ j₁
  exact (priced_exit P z₀ (localPower_pos l g y u p).le j₀ j₁ rfl u p).trans h₀.le

#print axioms exit_late

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
