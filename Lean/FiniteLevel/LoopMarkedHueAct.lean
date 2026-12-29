import LoopMarkedHueLink
/-!
# The projected linear row acts on each color by the same scalar coefficients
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

def channels (u : Row M) (e : Site M × Axis) : T :=
  WithLp.toLp 2 fun j => u (e,j)

def spinRow (g : SU) (u : Row M) : Row M :=
  fun i => Colour.adjoint g (channels u i.1) i.2

lemma channels_spin (g : SU) (u : Row M) (e : Site M × Axis) :
    channels (spinRow g u) e = Colour.adjoint g (channels u e) := rfl

lemma spin_scale (g : SU) (u : Row M) (t : ℝ) :
    spinRow g (t • u) = t • spinRow g u := by
  have h (e : Site M × Axis) : channels (t • u) e = t • channels u e := rfl
  funext i
  rw [spinRow,h,map_smul]
  rfl

lemma potential_sum (P : Potential l M) (x : Site (fine l M)) (u : Row M) :
    WithLp.toLp 2 (Chart.level (gaugeCopy P) x u) =
      ∑ e : Site M × Axis, P x 0 (e,0) • channels u e := by
  ext j
  simp [Chart.level,gaugeCopy,MatrixData.pairing,Fintype.sum_prod_type,
    singleChannel,channels,ite_mul]

lemma potential_spin (P : Potential l M) (x : Site (fine l M)) (g : SU) (u : Row M) :
    WithLp.toLp 2 (Chart.level (gaugeCopy P) x (spinRow g u)) =
      Colour.adjoint g (WithLp.toLp 2 (Chart.level (gaugeCopy P) x u)) := by
  rw [potential_sum,potential_sum,map_sum]
  exact sum_congr rfl fun e _ => by rw [channels_spin,map_smul]

#print axioms channels_spin
#print axioms spin_scale
#print axioms potential_sum
#print axioms potential_spin
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
