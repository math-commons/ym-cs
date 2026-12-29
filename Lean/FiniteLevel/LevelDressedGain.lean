import LevelDressedFees
/-!
# A bound proportional to the level divided by the coupling
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace YMCS.Level.PureGuard
namespace Dressed
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
open ScoreRows ScoreRows.Propagation Assembly YMCS.SeriesGradient YMCS.ClassicalTail
variable {η y h : ℝ} {R : Dens (fine l M)} {hr : 0 ≤ r}
variable {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V U)}
  {Y : Field (fine l M) → ℂ} {d : ℝ}
open Weighted
variable {C₁ K : ℝ} {i : ℕ}
open Schur.Window Schur.Window.Density
variable {I : Comparison.Laws (fine l M)} {ht : 0 < t} {A₀ : Field (fine l M) → ℝ}
open Vertex
theorem small_term (s : Scale l m H) (hn : 1 ≤ n) :
    supportPrice s (fee s (3*(J*n))) ≤ n * supportPrice s (fee s (3*J)) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e : 3*(J*(n:ℝ)) = (n:ℝ)*(3*J) := by ring
  have u : max 1 (fee s (3*J)) ≤ (n:ℝ) * max 1 (fee s (3*J)) :=
    le_mul_of_one_le_left (le_max_of_le_left zero_le_one) a
  have b : max 1 (fee s (3*(J*n))) ≤ n * max 1 (fee s (3*J)) := by
    unfold fee
    rw [e]
    exact max_le ((le_max_left _ _).trans u) (max_le
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
      ((le_max_right _ _).trans ((le_max_right _ _).trans u)))
  rw [supportPrice,supportPrice]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (weightLoss_pos s).le) (root_nn s)).trans_eq ?_
  ring

#print axioms small_term

theorem small_gain (s : Scale l m H) (hd : 0 < δ) (hn : 1 ≤ n)
    (ht : 0 < t) (hb : 0 < β) (units : OutputUnits β l t) :
    price s t δ 0 * supportPrice s (fee s (3*(J*n))) ≤
      constantAt s J δ*n/β*(δ/t)^2 := by
  have p := highRadius_pos s
  refine (mul_le_mul_of_nonneg_left (small_term s hn) (price_nn s ht hd 0)).trans_eq ?_
  rw [Vertex.price,pow_zero,mul_one,constantAt,← (show β*t^2 = l.val from units)]
  field_simp

#print axioms small_gain

end Dressed

end YMCS.Level.PureGuard
