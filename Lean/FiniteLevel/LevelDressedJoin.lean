import LevelDressedHeavy
/-!
# Combining separate real and phase charts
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
variable {G₁ G₂ : Dens M}

def join (G₁ G₂ : Dens M) : Dens M :=
  fun x => projectReal (G₁ x) + (G₂ x + (-1:ℝ) • projectReal (G₂ x))

theorem charge (a : pays hr C G₁) (b : pays hr C G₂) : pays hr (3*C) (join G₁ G₂) := by
  intro x
  unfold join
  refine (addCost _ _ _).trans (le_trans (add_le_add ((project_price _ _).trans (a x))
    (addCost _ _ _)) ?_)
  rw [scaleCost,abs_neg,abs_one,one_mul]
  exact (add_le_add le_rfl (add_le_add (b x) ((project_price _ _).trans (b x)))).trans_eq (by ring)

theorem evaluate_join {v : Space M} (a : 0 < y) (e : ‖v‖ ≤ y) :
    chartSum y (join G₁ G₂) v =
      ((chartSum y G₁ v).re:ℂ) + Complex.I * ((chartSum y G₂ v).im:ℂ) := by
  have p := scaled_bound a (e.trans_eq (one_mul y).symm)
  simp only [chartSum,YMCS.SeriesGradient.total,join,Complex.re_sum,Complex.im_sum,
    Complex.ofReal_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_eq _ _ p,map_add,map_add,map_smul,project_read _ _ p,project_read _ _ p,
    ← eval_eq _ _ p,Complex.real_smul]
  generalize evaluateReal (G₂ i) (divide y v) = z
  push_cast
  linear_combination -(Complex.re_add_im z)

#print axioms charge
#print axioms evaluate_join

end Dressed

end YMCS.Level.PureGuard
