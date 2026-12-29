import LevelChosenEnd
/-!
# Pointwise column bounds from the weighted moment
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weighted
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F} {k : ℤ}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
def Bound (s : Scale l m H) (W : Form F) :=
  ∀ i j (v : Colour.Triple), ‖column W i j v‖ ≤
    Real.exp (-(2*s.α)*dist (anchor l M i) (anchor l M j)) *
      constant m (H+m) s.α 26 * ‖v‖

theorem column_bound (s : Scale l m H)
    (w : Moment (anchor l M) (HighForm.root W.symm) α B)
    (p : 2*s.α ≤ α) (c : B ≤ constant m (H+m) s.α 26) : Bound s W := by
  intro i j v
  let d := dist (anchor l M i) (anchor l M j)
  have h : 0 ≤ d := dist_nonneg
  have y := w i (PiLp.single 2 j v) (Real.exp (-(2*s.α)*d)*‖v‖)
  refine (y ?_).trans ?_
  · intro k
    by_cases t : k = j
    · subst k
      rw [PiLp.single_eq_same,← mul_assoc,← Real.exp_add]
      refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
      change 0 ≤ α*d + -(2*s.α)*d
      linarith only [mul_le_mul_of_nonneg_right p h]
    rw [PiLp.single_apply,if_neg t,norm_zero]
    positivity
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (Real.exp_pos _).le)
    (norm_nonneg _)

#print axioms column_bound

end Weighted

end YMCS.Level.PureGuard
