import LevelDressedCubic
/-!
# Matching the incoming Hessian to the restored Gaussian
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
def base (β : ℝ) (A : Field (fine l M) → ℝ) (U : Field (fine l M)) :=
  Real.exp (-(β * A U))

variable (u : Slot l M → ℝ)

theorem matched {β R t : ℝ} (p : 0 < t) (b : OutputUnits β l t) (Z : Field (fine l M)) :
    Real.exp (-(t^2)⁻¹ * (costAt A V Z - costAt A V U - R^2 * length2 u / 2)) =
      base β A Z / base β A U *
      Real.exp ((distance l M U V - distance l M Z V) / (1 * t^2)) *
      restoreGaussian (sourceX R t u) := by
  rw [source_restore,base,base,← Real.exp_sub,← Real.exp_add,← Real.exp_add,costAt,costAt]
  unfold OutputUnits at b
  rw [← b]
  congr 1
  rw [div_eq_mul_inv _ (1 * t^2),_root_.mul_inv_rev]
  have : (t^2:ℝ) ≠ 0 := by positivity
  field_simp
  ring

#print axioms matched

end Dressed

end YMCS.Level.PureGuard
