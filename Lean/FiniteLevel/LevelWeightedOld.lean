import LevelWeightedCompose
/-!
# Substitution for an arbitrary incoming classical action
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace YMCS.Level.PureGuard
namespace Weighted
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
theorem previous (p : Patch s W U h) (ph : 0 < h) (a : h ≤ y)
    (b : s.r ≤ r) (f : Paid hr C y β A) :
    ∃ D : Site (fine l M) → HighSeries l M, (∀ x, BoundAt s x (D x) C) ∧
      ∀ u, ∀ q : ∀ j, |u j| ≤ 1, ∑ x, evaluate (unitPoint u q) (D x) =
        ↑(normalizedAction β A (shifted W U (scaleHigh s) u)) := by
  obtain ⟨Q,pr,v⟩ := f
  refine ⟨p.make y Q,p.cost ph a b pr,?_⟩
  intro u q
  have small := scaled_bound (ph.trans_le a)
    ((p.small u q).trans (a.trans_eq (one_mul y).symm))
  rw [p.evaluate ph a,chartSum,v _ small,at_divide (ph.trans_le a),p.trueAt u q]

#print axioms previous

end Weighted

end YMCS.Level.PureGuard
