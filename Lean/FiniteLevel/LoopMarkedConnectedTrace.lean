import LoopMarkedPairEstimate

/-!
# A fourth-order connected bound for two closed traces, including arbitrary lags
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

def covarianceAt (W : CoreForm E t 0) (C D : Contour (fine l M)) (ε r : ℝ)
    (U : Modes l M → ℂ) :=
  response r U (centeredPair W C D ε) -
    response r U (delta W C ε) * response r U (delta W D ε)

include mv W src hb same

lemma mean_bound (C : Contour (fine l M)) (ht : 0 ≤ t) :
    ‖response (δ/ε) (signedPacket W G ε (δ/ε)) (delta W C ε)‖ ≤
      charge t C * (3/δ^2 + fee s δ * ε^2) * ε^2 := by
  have h := (centered_price mv W src hb same C ht).2
  obtain ⟨a,d,_⟩ := physical_disc src
  have p := factor_bounds (div_pos d a)
  have u := variance_nonneg W C
  have k : ‖quadratic W C ε δ‖ ≤ 3/2 * ε^2 * (2 * charge t C / δ^2) := by
    change ‖-((ε^2 * factor (δ/ε) * (3 * varianceOf W C) : ℝ) : ℂ) / 2‖ ≤ _
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg
      (by have := p.1; positivity),Complex.norm_ofNat]
    have v := centered_mass mv W src hb same C ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 3/2*ε^2))
    nlinarith [mul_le_mul_of_nonneg_left p.2.1.le (mul_nonneg (sq_nonneg ε) u)]
  have y := (norm_add_le _ _).trans (add_le_add h k)
  rw [sub_add_cancel] at y
  exact y.trans (le_of_eq (by ring))

theorem connected_trace (C D : Contour (fine l M)) (ht : 0 ≤ t) :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧
    ‖covarianceAt W C D ε (δ/ε) U‖ ≤
      charge t C * charge t D * (fee s δ + (3/δ^2 + fee s δ*ε^2)^2) * ε^4 := by
  obtain ⟨z,k⟩ := pair_mean mv W src hb same C D ht
  have e := mean_bound mv W src hb same C ht
  have f := mean_bound mv W src hb same D ht
  have h := (norm_mul_le _ _).trans (mul_le_mul e f (norm_nonneg _) ((norm_nonneg _).trans e))
  exact ⟨z,(norm_sub_le _ _).trans ((add_le_add k h).trans (le_of_eq (by ring)))⟩

#print axioms mean_bound
#print axioms connected_trace
end YMCS.Torus.WilsonLoop.Marked.Ball

