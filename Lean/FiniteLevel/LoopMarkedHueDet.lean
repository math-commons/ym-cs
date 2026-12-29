import LoopMarkedHueDisplaced
/-!
# The determinant and the complete stationary scalar survive a change of color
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

include mv hu hg

lemma spin_det :
    LinearMap.det (Angular.whiten V ε) = LinearMap.det (Angular.whiten W ε) := by
  let e : Modes l M ≃ₗ[ℝ] Modes l M :=
    LinearEquiv.piCongrRight (fun _ => (Colour.adjoint g).toLinearEquiv)
  have h : Angular.whiten V ε =
      e.toLinearMap.comp ((Angular.whiten W ε).comp e.symm.toLinearMap) := by
    refine LinearMap.ext fun X => ?_
    obtain ⟨x,rfl⟩ := e.surjective X
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact congrArg WithLp.ofLp (spin_offset (ε:=ε) mv g hu hg W V x)
  rw [h,LinearMap.det_conj]

lemma spin_distance :
    Vacuum.distance l M (E.center (expPoint t (spinRow g u))) (expPoint t (spinRow g u)) =
      Vacuum.distance l M (E.center (expPoint t u)) (expPoint t u) := by
  rw [(spin_center mv g hu hg).1,exp_spin]
  exact equal_distance l M (fun _ => g) _ _

theorem spin_common (h : 0 < ε) :
    Comparison.common volume V ε (δ/ε) = Comparison.common volume W ε (δ/ε) := by
  rw [Comparison.common,Comparison.common,stationaryFactor,stationaryFactor,
      ← Angular.whiten_det V h,← Angular.whiten_det W h,spin_det mv g hu hg W V,
      normalized_kernel,normalized_kernel,spin_distance mv g hu hg]

#print axioms spin_det
#print axioms spin_distance
#print axioms spin_common
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
