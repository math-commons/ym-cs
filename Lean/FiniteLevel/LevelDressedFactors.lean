import LevelDressedRows
/-!
# Exact Gaussian and Haar factors with a long-range root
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
variable (u : Slot l M → ℝ) (f : ∀ i, |u i| ≤ 1)
include f

theorem real_factor (a : Heavy s Z C L) (p : 0 < t) (b : OutputUnits β l t) :
    Complex.exp ((Slice.test (classical L) t u f).re:ℂ) =
      Complex.ofReal (base β A (shifted Z U (scaleHigh s) u) / base β A U *
        Real.exp ((distance l M U V - distance l M (shifted Z U (scaleHigh s) u) V) /
          (1 * t^2)) * restoreGaussian (sourceX (scaleHigh s) t u)) := by
  rw [Slice.test,Fintype.sum_sum_type]
  simp only [classical,Sum.elim_inl,Sum.elim_inr,surplus,map_smul,Complex.real_smul,
    map_zero,mul_zero,sum_const_zero,add_zero,← mul_sum,cubic a u f]
  rw [← mul_assoc (↑(t^2):ℂ)⁻¹,show (↑(t^2):ℂ)⁻¹ * ↑(-1:ℝ) = Complex.ofReal (-(t^2)⁻¹) by simp,
    ← Complex.ofReal_mul,Complex.ofReal_re,← Complex.ofReal_exp,matched u p b]

theorem haar_factor (b : Bound s Z) (p : 0 ≤ z) (k : z ≤ allowed s) :
    Complex.exp (∑ i, evaluate (unitPoint u f) (fromDegree 1 (jacSeries Z s z i))) =
      ↑(haarSin (offset Z (s.σ*z) (wave u))) := by
  have f := (jacobian b p k).2
  rw [change_log,f,f,wave_zero,offset_zero]
  have t : haarSin (0 : Space2 l M) = 1 := by simp [haarSin]
  rw [t,Complex.ofReal_one,div_one]

#print axioms real_factor
#print axioms haar_factor

end Dressed

end YMCS.Level.PureGuard
