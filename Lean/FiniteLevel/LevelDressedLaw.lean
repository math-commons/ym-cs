import LevelDressedJoin
import LevelDressedMatch
/-!
# The whole signed density up to a nonzero scalar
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
def Density (hr : 0 ≤ r) (K ρ h β : ℝ) (I : Comparison.Laws (fine l M)) (A : Field (fine l M) → ℝ) :=
  ∃ (G : Dens (fine l M)) (c : ℂ), pays hr K G ∧ c ≠ 0 ∧
    ∀ v : Space (fine l M), ‖v‖ ≤ h →
      c * I.a (lift v) = Complex.exp (chartSum ρ G v) * base β A (lift v)

theorem density (a : Tent.LocalCorrection ht J ρ h β n I A₀)
    (b : SignedInput.Rows I ht J ρ h n) (p : 0 < ρ) (small : h ≤ ρ) :
    Density ht.le (3*(J*n)) ρ h β I (normalizedAction β A₀) := by
  obtain ⟨G₁,u,q,_,e⟩ := a
  obtain ⟨G₂,w,c,j,f⟩ := b
  have nc : c ≠ 0 := norm_ne_zero_iff.mp (by rw [j]; norm_num)
  refine ⟨join G₁ G₂,Complex.exp (-(u:ℂ))*c,charge q w,mul_ne_zero
      (Complex.exp_ne_zero _) nc,?_⟩
  intro v i
  rw [mul_assoc,← (f v i).2,e v i,evaluate_join p (i.trans small),base,
    Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

#print axioms density

end Dressed

end YMCS.Level.PureGuard
