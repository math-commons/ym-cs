import LoopMarkedHueDet
/-!
# Full signed covariance on every pair of rotated low assignments
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Hue
open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Combined Combined.Axial
open Schur.Estimate LatticePaths Prediction Germ Stationary
open ScoreRows ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.XJ.Match.Compatible.LocalLift
variable {l : ℕ+} {M : Shape} {β τ r c : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    {P : Potential l M} {S : EdgeRows l M} (rep : Representative B P S r c)
    {k : ℤ} {p : Setup l τ k} {H : ℝ}
open Matrix Comparison Stable YMCS.MeanSeries
variable {t b ε δ ξ : ℝ} {m H₀ R K : ℝ} {s₀ s : Scale l m H₀}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {E : Branch l M β τ A}
    {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable (g : SU) {u : Row M} (hu : ‖u‖ ≤ b) (hg : ‖spinRow g u‖ ≤ b)
   (W : CoreForm E t u) (V : CoreForm E t (spinRow g u))
open MeasureTheory
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)

include mv hu hg adm in
theorem spin_packet (h : 0 < ε) (X : Modes l M) :
    signedPacket V G ε (δ/ε) (act g X) = signedPacket W G ε (δ/ε) X := by
  have d : Vacuum.distance l M (rotate (fun _ => g) (displaced W ε X))
      (expPoint t (spinRow g u)) = Vacuum.distance l M (displaced W ε X) (expPoint t u) := by
    rw [exp_spin]
    exact equal_distance l M (fun _ => g) _ _
  have z : restoreGaussian (act g X) = restoreGaussian X :=
    restore_pair (l:=l) (M:=M) (fun _ => g) X
  dsimp only [signedPacket,ratioWeight]
  rw [spin_common mv g hu hg W V h,spin_displaced mv g hu hg W V,adm.inv,
    spin_distance mv g hu hg,d,spin_offset mv g hu hg W V,haar_pair,z]

include mv hu hg in
theorem wired (P : Potential l M) (X : Modes l M) :
    rotate (fixedGauge (gaugeCopy P) t (spinRow g u)) (displaced V ε (act g X)) =
      rotate (fun _ => g) (rotate (fixedGauge (gaugeCopy P) t u) (displaced W ε X)) := by
  rw [spin_displaced mv g hu hg W V]
  funext e
  simp only [rotate,gauge_spin]
  group

#print axioms spin_packet
#print axioms wired
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
