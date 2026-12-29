import LevelDressedLaw
/-!
# A ratio formula in the independent mode variables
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
structure Light (s : Scale l m H) (Z : Form (Slice.bare l M 1 A V U))
    (K β : ℝ) (I : Comparison.Laws (fine l M)) (D : Site (fine l M) → HighSeries l M) : Prop where
  price : ∀ x, BoundAt s x (D x) K
  ratio : ∀ u, ∀ f : ∀ j, |u j| ≤ 1,
    I.a (shifted Z U (scaleHigh s) u) / I.a U =
      Complex.exp (∑ x, evaluate (unitPoint u f) (fromDegree 1 (D x))) *
        ((base β A (shifted Z U (scaleHigh s) u) / base β A U:ℝ):ℂ)

theorem light_at (p : Patch s Z U d) (pd : 0 < d) (a : d ≤ h) (hy : h ≤ ρ)
    (b : s.r ≤ r) (law : Density hr K ρ h β I A) :
    ∃ D, Light s Z K β I D := by
  obtain ⟨G,c,w,nc,j⟩ := law
  have eq (u) (f : ∀ i, |u i| ≤ 1) :
      c * I.a (shifted Z U (scaleHigh s) u) =
        Complex.exp (∑ x, evaluate (unitPoint u f) (p.make ρ G x)) *
          base β A (shifted Z U (scaleHigh s) u) := by
    rw [p.evaluate pd (a.trans hy),← p.trueAt u f]
    exact j _ ((p.small u f).trans a)
  have e := eq 0 (by simp)
  rw [shifted_zero] at e
  refine ⟨_,p.cost pd (a.trans hy) b w,?_⟩
  intro u f
  rw [← mul_div_mul_left _ _ nc,eq u f,e,change_log,Complex.ofReal_div,mul_div_mul_comm]

#print axioms light_at

end Dressed

end YMCS.Level.PureGuard
