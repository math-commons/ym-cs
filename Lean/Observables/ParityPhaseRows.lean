import ParityPhaseRadius
import HistoryFactor
/-!
# A spatial logarithm of the normalized high integral
-/
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
variable {l : ℕ+} {M : Shape} {J : Type}
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} {s : Scale l m H} {P : Parameters}
namespace Coarse
open YMCS.AnalyticHistory YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
open YMCS.MeanSeries Continuation ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving
variable [LinearOrder (Free l M)] {G : Source l M (AngleSlot M)}
variable (b : Anchors s (corners l M) C G) (a : Ready s C P) (hl : 2 ≤ l.val)

def phaseRows (s : Scale l m H) (G : Source l M (AngleSlot M)) (P : Parameters) :=
  rawHigh s (corners l M) G volume coordinates P

include hl b a in
theorem phase_rows (u : AngleSlot M → ℝ) (hu : ScoreRows.Propagation.Box u) :
    Complex.exp (sumAt (phaseRows s G P) u) = mixIntegral s P G u hu := by
  have e := unit_coordinates (l:=l) s.disk.data.pos M
  obtain ⟨_,f⟩ := OutputRow.through (weighted s (corners l M) G) P volume triple_dim
    a.slack external (locate ∘ tail) id s.disk.data.pos.le e
    (fun x y => mul_le_mul_of_nonneg_right (no_loss s hl) dist_nonneg)
    (Coarse.slots (corners l M)) (budget s _ G b a) (size_nn _)
    (contains s _ G) (cover _) (reduction s _)
  have j := f (unitPoint u hu)
  rw [← unit_total _ hu]
  simp only [phaseRows,rawHigh,YMCS.AnalyticHistory.total,YMCS.AnalyticHistory.raw,
    Pi.zero_apply,zero_add,map_sum,sum_fiberwise]
  simp only [read_coordinate] at j
  exact j

include hl b a in
theorem phase_rows_price :
    YMCS.AnalyticHistory.fits s.disk.data.pos (phaseRows s G (enlarge P))
      (phaseCost l P.δ * P.t^2) := by
  have e := unit_coordinates (l:=l) s.disk.data.pos M
  intro y
  exact (fresh_price s _ G volume coordinates s.disk.data.pos b a.enlarge e hl le_rfl y).trans
    (mul_le_mul_of_nonneg_right (phaseCost_bound l P) (sq_nonneg _))

#print axioms phase_rows
#print axioms phase_rows_price
end Coarse
end YMCS.Torus.Vacuum.Slice.TwoFields
end
