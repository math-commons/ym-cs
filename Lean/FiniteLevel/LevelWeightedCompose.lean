import LevelWeightedDivide
/-!
# Incoming analytic rows compose with the true displaced fields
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
variable (p : Patch s W U h) (ph : 0 < h) (a : h ≤ y)

def Patch.make (y : ℝ) (R : Dens (fine l M)) (x : Site (fine l M)) := subst (R x) (p.slots y)

include ph a
theorem Patch.cost (b : s.r ≤ r) (f : pays hr C R) (x : Site (fine l M)) :
    BoundAt s x (p.make y R x) C := by
  have e := AbsoluteComposition.move (markAt l M) s.disk.data.pos.le (fineMark (fine l M))
    hr {locate x} id (R x) (p.slots y)
    (fun _ _ => mul_le_mul_of_nonneg_right b dist_nonneg) (p.fits ph a)
  rw [Set.image_id] at e
  exact e.trans (f x)

theorem Patch.evaluate (R : Dens (fine l M)) (u : Slot l M → ℝ) (f : ∀ j, |u j| ≤ 1) :
    ∑ x, evaluate (unitPoint u f) (p.make y R x) = chartSum y R (p.coords u) := by
  have v := scaled_bound (ph.trans_le a)
    ((p.small u f).trans (a.trans_eq (one_mul y).symm))
  rw [chartSum,YMCS.SeriesGradient.total]
  refine sum_congr rfl fun x _ => ?_
  rw [eval_eq _ _ v]
  exact AbsoluteComposition.eval (markAt l M) s.disk.data.pos.le Set.univ (fineMark (fine l M))
    (R x) (p.slots y) (fun _ => Set.mem_univ _) (p.fits ph a) _ _
    (fun j => by unfold unitPoint; rw [Occurrence.point]; exact p.reads ph a u f j)

#print axioms Patch.cost
#print axioms Patch.evaluate

end Weighted

end YMCS.Level.PureGuard
