import LoopMarkedFourthTrace

/-!
# Sixth-order connected estimate with the physical finite-radius subtraction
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


def crossBill (s : Scale l m H) (δ ε : ℝ) :=
  sixth s δ + fee s δ * (6/δ^2 + fee s δ*ε^2)

include mv W src hb same

lemma quadratic_size (C : Contour (fine l M)) (ht : 0 ≤ t) :
    ‖quadratic W C ε δ‖ ≤ charge t C * (3/δ^2) * ε^2 := by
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
  exact k.trans (le_of_eq (by ring))

theorem partner_size (C D : Contour (fine l M)) (ht : 0 ≤ t) :
    let U := signedPacket W G ε (δ/ε)
    ‖response (δ/ε) U (delta W C ε) * response (δ/ε) U (delta W D ε) -
      quadratic W C ε δ * quadratic W D ε δ‖ ≤
      charge t C * charge t D * fee s δ * (6/δ^2 + fee s δ * ε^2) * ε^6 := by
  let Y (C : Contour (fine l M)) :=
    response (δ/ε) (signedPacket W G ε (δ/ε)) (delta W C ε)
  have u := (centered_price mv W src hb same C ht).2
  have v := (centered_price mv W src hb same D ht).2
  have g := mean_bound mv W src hb same D ht
  have h := quadratic_size mv W src hb same C ht
  have e := (norm_mul_le _ _).trans (mul_le_mul u g (norm_nonneg _) ((norm_nonneg _).trans u))
  have f := (norm_mul_le _ _).trans (mul_le_mul h v (norm_nonneg _) ((norm_nonneg _).trans h))
  change ‖Y C * Y D - _‖ ≤ _
  rw [show Y C * Y D - quadratic W C ε δ * quadratic W D ε δ =
    (Y C - quadratic W C ε δ) * Y D + quadratic W C ε δ * (Y D - quadratic W D ε δ) by ring]
  exact (norm_add_le _ _).trans ((add_le_add e f).trans (le_of_eq (by ring)))

theorem clipped_connected (C D : Contour (fine l M)) (ht : 0 ≤ t) :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧
    ‖covarianceAt W C D ε (δ/ε) U - leadingCov W C D ε δ‖ ≤
      charge t C * charge t D * crossBill s δ ε * ε^6 := by
  obtain ⟨z,h⟩ := quartic_mean mv W src hb same C D ht
  have p := partner_size mv W src hb same C D ht
  have y := (norm_sub_le _ _).trans (add_le_add h p)
  rw [sub_sub_sub_comm, fourth_cov mv W C D
    (div_pos (physical_disc src).2.1 (physical_disc src).1)] at y
  exact ⟨z,y.trans (le_of_eq (by unfold crossBill; ring))⟩

#print axioms quadratic_size
#print axioms partner_size
#print axioms clipped_connected
end YMCS.Torus.WilsonLoop.Marked.Ball
