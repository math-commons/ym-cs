import LevelWeightedColumn
/-!
# Weighted inverse-root rows on general stationary branches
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
theorem Bound.rows (w : Bound s W) (i : Free l M) (v : Modes l M) {δ : ℝ}
    (h : ∀ j, ‖v j‖ ≤ δ) :
    ∑ j, Real.exp (s.α*dist (anchor l M i) (anchor l M j)) * ‖column W i j (v j)‖ ≤
      rowBound l m H s.α * δ := by
  have n := (norm_nonneg _).trans (h i)
  have z := (HighForm.Series.positive (add_pos s.decay.k s.decay.p) s.decay.t).le
  unfold rowBound
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (high_shell s.decay.e i) z) n)
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (w i j (v j)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,
    show s.α*dist (anchor l M i) (anchor l M j) + -(2*s.α)*dist (anchor l M i) (anchor l M j) =
      -s.α*dist (anchor l M i) (anchor l M j) by ring]
  exact mul_le_mul_of_nonneg_left (h j) (by positivity)

#print axioms Bound.rows

end Weighted

end YMCS.Level.PureGuard
