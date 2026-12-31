import JetLagWindow
/-!
# Only the uncorrected connected prefixes are needed by the odd response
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
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow

variable (i : Fin (h.n+1)) {n : ℕ} (hn : n ≤ i.val)
variable (q : t.Readings) (c : t.Expansions)


variable (v : t.Views n)

def lastBond (n : ℕ) := t.approximate i (fun y =>
  ∑ k ∈ segment (h.n+1) i.val n, y.term c 16 k)

theorem last_read (U : t.Domain i) :
    (t.shortPair i q c n U).im = (t.lastBond i c n U).im := by
  unfold shortPair lastBond approximate
  split
  · simp [Complex.im_sum,Trail.correction,ReferencePair.truncate]
  rfl

theorem last_mean :
    t.lagMean i hn q c v = (v i hn).mean.estimatedMean (t.lastBond i c n) 4 := by
  apply Probe.mean_congr
  intro Y
  apply Probe.same_second
  exact fun _ => t.last_read i q c _

theorem last_formula :
    t.limitedAt q c v i =
      t.sampledMain q i + t.residual q i +
        ((v i hn).mean.estimatedMean (t.lastBond i c n) 4 +
          (v i hn).right.estimatedPair 0 (t.shortSingle i c n 1) 4 +
          (v i hn).left.estimatedPair 1 (t.shortSingle i c n 0) 4) := by
  rw [limitedAt,dif_pos hn,shortProbe,t.last_mean]
  rfl

#print axioms last_mean
#print axioms last_formula
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
