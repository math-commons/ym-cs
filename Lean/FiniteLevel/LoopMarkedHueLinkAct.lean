import LoopMarkedHueAct
/-!
# Exact endpoint rotations of the selected normalized quaternion gauge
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
open Matrix Stable YMCS.MeanSeries
variable {t b ε δ ξ : ℝ} {m H₀ R K : ℝ} {s₀ s : Scale l m H₀}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {E : Branch l M β τ A}
    {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)

lemma link_spin (g : SU) (v : T) :
    ScoreRows.link (Colour.adjoint g v) = g * ScoreRows.link v * g⁻¹ := by
  have h : Vacuum.line (Colour.adjoint g v) 1 =
      g.val * Vacuum.line v 1 * (g⁻¹).val := by
    simp only [Vacuum.line,Complex.ofReal_one,one_smul,mul_add,add_mul,mul_one,
      Torus.mul_inv]
    exact congrArg (1 + ·) (Colour.represent g v)
  apply Subtype.ext
  change Prediction.choose (Vacuum.line (Colour.adjoint g v) 1) (1:Block) =
    g.val * Prediction.choose (Vacuum.line v 1) (1:Block) * (g⁻¹).val
  rw [h,← choose_frame,mul_one,Torus.mul_inv]

lemma gauge_spin (P : Potential l M) (x : Site (fine l M)) (g : SU) (u : Row M) :
    fixedGauge (gaugeCopy P) t (spinRow g u) x =
      g * fixedGauge (gaugeCopy P) t u x * g⁻¹ := by
  rw [fixedGauge,← spin_scale,fixedGauge]
  have h := congrArg WithLp.ofLp (potential_spin P x g ((t/2) • u))
  exact (congrArg ScoreRows.link h).trans (link_spin _ _)

lemma exp_spin (g : SU) (u : Row M) :
    expPoint t (spinRow g u) = rotate (fun _ => g) (expPoint t u) := by
  funext i
  change Colour.move ((t/2) • channels (spinRow g u) i) =
    g * Colour.move ((t/2) • channels u i) * g⁻¹
  rw [channels_spin,← map_smul,Colour.intertwine,mul_inv_cancel_right]

#print axioms link_spin
#print axioms gauge_spin
#print axioms exp_spin
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
