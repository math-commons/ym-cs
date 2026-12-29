import LoopMarkedCrossLoss
import LoopMarkedClippedCov

/-!
# Actual signed connected covariance with explicit sixth-order price
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}


def leading (W : CoreForm E t 0) (C D : Contour (fine l M)) :=
  3/2 * (pairing (loopRow W C) (loopRow W D))^2

def fullBill (s : Scale l m H) (δ ε : ℝ) := crossBill s δ ε + 2816/(3*δ^6)

variable (C D : Contour (fine l M))

lemma clipping (a : 0 < ε) (d : 0 < δ) :
    ‖leadingCov W C D ε δ - ((ε^4 * leading W C D : ℝ) : ℂ)‖ ≤
      704/(3*δ^2) * (varianceOf W C * varianceOf W D) * ε^6 := by
  rw [leadingCov,← Complex.ofReal_sub,← mul_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ ε^4)]
  refine (mul_le_mul_of_nonneg_left
    (cross_loss (div_pos d a) (loopRow W C) (loopRow W D))
    (by positivity : 0 ≤ ε^4)).trans (le_of_eq ?_)
  unfold varianceOf
  field_simp

include mv W src hb same

theorem connected_price (ht : 0 ≤ t) :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧
    ‖covarianceAt W C D ε (δ/ε) U - ((ε^4 * leading W C D : ℝ) : ℂ)‖ ≤
      charge t C * charge t D * fullBill s δ ε * ε^6 := by
  obtain ⟨z,h⟩ := clipped_connected mv W src hb same C D ht
  obtain ⟨a,d,_⟩ := physical_disc src
  have j := clipping W C D a d
  have g := centered_mass mv W src hb same C ht
  have u := mul_le_mul g (centered_mass mv W src hb same D ht)
    (variance_nonneg W D) ((variance_nonneg W C).trans g)
  have p := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 704/(3*δ^2))
  have v := j.trans (mul_le_mul_of_nonneg_right p (by positivity))
  have y := (norm_add_le _ _).trans (add_le_add h v)
  rw [sub_add_sub_cancel] at y
  refine ⟨z,y.trans (le_of_eq ?_)⟩
  unfold fullBill
  field_simp
  ring

#print axioms clipping
#print axioms connected_price
end YMCS.Torus.WilsonLoop.Marked.Ball
