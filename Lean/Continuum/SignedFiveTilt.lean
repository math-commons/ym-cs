import SignedFiveHeat
/-! Exponential suppression for the sum over a whole block. The tilt is taken once. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall
variable {i j n : ℕ} {C v : ℝ} {f : Probe}

theorem cost_large (h : 0 < i) {w : Field (board r i) → ℝ} (b : Continuous w)
    (g : ∀ U, 0 ≤ w U) (p : 0 ≤ β) (q : SingleMoment w (mass (board r i) w) (1/2) β (logRate C β j)) {F : Probe} (b₀ : m ≤ r+1) (t : Spends r i m v F) :
    onBoard w (fill r i F) ≤
      Real.exp (logRate C β j - 1/2*β*((i:ℝ)^3*v)) := by
  let V := board r i
  let f := fill r i F
  let u := (1:ℝ)/2*β*((i:ℝ)^3*v)
  have a : Integrable (fun U => w U / mass V w * f.f (input U)) (prior V) :=
    (query V f).weight (int_real (b.div_const _))
  rw [sub_eq_neg_add,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q.2 (Real.exp_pos (-u)).le)
  rw [← integral_const_mul]
  refine integral_mono a (q.1.const_mul _) ?_
  intro U
  change w U / mass V w * f.f (input U) ≤ Real.exp (-u) *
    (w U / mass V w * Real.exp (energyWeight (1/2) β U))
  rw [mul_left_comm (Real.exp (-u))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (g U) (integral_nonneg g))
  by_cases e : f.f (input U) = 0
  · rw [e]
    positivity
  refine (f.hi _).trans ?_
  rw [← Real.exp_add,Real.one_le_exp_iff]
  rw [add_comm,← sub_eq_add_neg]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (copies_spend h b₀ t U e) (by positivity))

theorem cost_terminal (p : 0 ≤ β) (k : ℤ) (h : 0 < i)
    (q : tiltedCube β C (4*(n+1)*i) (Torus.gauge β)) (t : Real.log β ≤ (i:ℝ)^3)
    (b₀ : m ≤ radius n + 1) (y : Spends (radius n) i m v f) :
    readout β k (board (radius n) i) (fill (radius n) i f) ≤
      Real.exp (((2*i:ℕ):ℝ)^3 * (overhead k n C - β*v/16)) := by
  unfold tiltedCube at q
  rw [← layout_board] at q
  have a := cost_large h (gauge_continuous β) (fun U => (gauge_pos β U).le) p q b₀ y
  refine ((terminal_bound p k _ _).trans (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,board_volume _ h,logRate,overhead]
  push_cast
  linarith only [t,show 0 ≤ (i:ℝ)^3 by positivity]


end YMCS.Marked.Shell.LocalPhase
end
