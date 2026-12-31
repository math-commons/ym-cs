import ParityMeanCancel
import JetLagLocal
/-!
# Simultaneous cancellation on the physical path

The selection is made before the band, the prefix length, and the three
views are specified. Arbitrary representatives need not share the source.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)
open Torus.ParityClover Torus.ParityClover.Flow

def SharedReadings (q : t.Readings) := ∀ i, (q i).Shared

theorem shared_readings : ∃ q : t.Readings, t.SharedReadings q := by
  have good (i : Fin (h.n+1)) : ∃ q : (t.tests i).Terms, q.Shared :=
    (t.tests i).choose_shared (t.edge i).w.common
  choose q e using good
  exact ⟨q,e⟩

variable {t} {q : t.Readings} (a : t.SharedReadings q)
include a

theorem SharedReadings.vanish (i : Fin (h.n+1)) :
    t.residual q i = 0 := higher_zero (a i)

theorem SharedReadings.response (c : t.Expansions) (i : Fin (h.n+1)) :
    t.responseAt q c i = t.main q i + t.transport q c i := by
  rw [t.components,a.vanish,add_zero]

variable (t) (i : Fin (h.n+1)) {n : ℕ} (hn : n ≤ i.val)
  (c : t.Expansions) (v : t.Views n)

omit a in
def recentTransport :=
  (v i hn).mean.estimatedMean (t.lastBond i c n) 4 +
    (v i hn).right.estimatedPair 0 (t.shortSingle i c n 1) 4 +
    (v i hn).left.estimatedPair 1 (t.shortSingle i c n 0) 4

variable {t} in
theorem SharedReadings.limited :
    t.limitedAt q c v i = t.sampledMain q i + t.recentTransport i hn c v := by
  rw [t.last_formula i hn,a.vanish,add_zero]
  rfl

#print axioms shared_readings
#print axioms SharedReadings.vanish
#print axioms SharedReadings.response
#print axioms SharedReadings.limited
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
