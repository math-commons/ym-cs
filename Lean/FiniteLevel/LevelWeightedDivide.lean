import LevelWeightedPatch
/-!
# Shrinking the displaced coordinates to the incoming chart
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
variable (p : Patch s W U h)  (ph : 0 < h)

def Patch.slots (y : ℝ) (i : AngleSlot (fine l M)) := (h/y) • p.map i

include ph
theorem Patch.fits (a : h ≤ y) (i : AngleSlot (fine l M)) :
    cost (w (markAt l M) s.disk.data.pos.le {fineMark (fine l M) i}) (p.slots y i) ≤ 1 := by
  have hy := ph.trans_le a
  rw [slots,scaleCost,abs_of_pos (div_pos ph hy)]
  exact (mul_le_of_le_one_right (div_pos ph hy).le (p.bound i)).trans
    ((div_le_one hy).mpr a)

theorem Patch.reads (a : h ≤ y) (u : Slot l M → ℝ) (f : ∀ i, |u i| ≤ 1)
    (i : AngleSlot (fine l M)) :
    evaluate (unitPoint u f) (p.slots y i) = ↑(divide y (p.coords u) i) := by
  have hy := ph.trans_le a
  rw [slots,map_smul,p.eval,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  change h/y * (h⁻¹ * _) = y⁻¹ * _
  have w := ph
  field_simp

#print axioms Patch.fits
#print axioms Patch.reads

end Weighted

end YMCS.Level.PureGuard
