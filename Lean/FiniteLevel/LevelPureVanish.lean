import LevelPureInputs
/-!
# The whole rising prefix loses a uniformly vanishing fraction of the original mass
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

variable {k j n m : ℕ} {D θ σ x : ℝ} {g : Grid D θ k l.val} {R : Shape3} {B : Schedule}
open SiteCut (Place)

theorem saving_zero (g : Grid D θ k l.val) (hr : 0 < r) :
    Tendsto (fun j => saving (betaAt g.scheme j) (r/2)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_sqrt_atTop.comp (growing g)).atTop_mul_const
    (half_pos hr)).atTop_div_const (by norm_num : (0:ℝ)<8)
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

theorem absorb_count (g : Grid D θ k l.val) (v : π*θ ≤ 1) (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, ∀ n, n ≤ j →
      ((n:ℝ)+1) * saving (betaAt g.scheme j) r ≤ saving (betaAt g.scheme j) (r/2) := by
  filter_upwards [(growing g).eventually (root_space zero_lt_one (half_pos hr))] with j h
  intro n hn
  have a : (n:ℝ)+1 ≤ (l.val:ℝ)^j := by
    have d : n+1 ≤ l.val^j := by
      refine (Nat.succ_le_succ hn).trans ?_
      exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left g.dil j)
    exact_mod_cast d
  have b := a.trans (pay_grid g v j).1
  have u : (n:ℝ)+1 ≤ exp (√(betaAt g.scheme j)*(r/2)/8) := by
    rw [one_mul] at h
    exact (b.trans (le_self_pow₀ (le_trans (by simp) b) (by decide))).trans h
  unfold saving
  refine (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans ?_
  rw [← exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

#print axioms saving_zero
#print axioms absorb_count

end YMCS.Level.PureGuard
