import LoopMarkedMeasured
import LoopMarkedLengthBill

/-!
# Normalized physical Wilson expectation with no cutoff-smallness assumption on the tag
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

def traceRatio (W : CoreForm E t 0) (C : Contour (fine l M)) (ε δ : ℝ)
    (D : Modes l M → ℂ) :=
  partition (δ/ε) (fun X => D X * C.value (displaced W ε X)) / partition (δ/ε) D

lemma delta_read (C : Contour (fine l M)) (D : Modes l M → ℂ)
    (z : partition (δ/ε) D ≠ 0) :
    response (δ/ε) D (delta W C ε) = traceRatio W C ε δ D - 1 := by
  let ν := product (Free l M) (δ/ε)
  have d : Integrable D ν := by
    by_contra h
    exact z (integral_undef h)
  have c : Integrable (fun X => D X * C.value (displaced W ε X)) ν := by
    have cont : Continuous (fun X => C.value (displaced W ε X)) := by
      have k : Continuous (fun X => delta W C ε X + 1) :=
        (delta_continuous W C).add continuous_const
      simpa [delta] using k
    refine (d.norm).mono' (d.aestronglyMeasurable.mul cont.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun X => (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (C.bound _))
  rw [traceRatio,← div_self z,← sub_div]
  unfold partition response
  erw [← integral_sub c d,← integral_div]
  apply integral_congr_ae
  filter_upwards with X
  rw [TiltProduct.law,div_mul_eq_mul_div,delta,mul_sub,mul_one]

include mv W src hb same rt ok in
theorem with_history (C : Contour (fine l M)) :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧
    ‖traceRatio W C ε δ D - 1 - quadratic W C ε δ‖ ≤
      allowance hσ (locate ∘ AnalyticHistory.tail) (contourSeries t C) o s *
        (High.expense δ 4 * ε^4) := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  obtain ⟨z,k⟩ := signed_direct mv W src hL hb (contour_read t b C) P hσ rt q o ok
  rw [delta_read W C _ z] at k
  exact ⟨z,k⟩

include mv W src hb same in
theorem physical_trace (C : Contour (fine l M)) (ht : 0 ≤ t) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧
    ‖traceRatio W C ε δ D - 1 - quadratic W C ε δ‖ ≤
      (2*Real.exp 8*(1 + (Real.exp (2*t*C.word.length) - 1)^2) / quota s) *
        (High.expense δ 4 * ε^4) := by
  obtain ⟨nz,u⟩ := measured mv W src hb same C
  rw [delta_read W C _ nz] at u
  exact ⟨nz,u.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (full_price ht C)
      (by positivity)) (zero_le_one.trans quota_one))
    (mul_nonneg (expense_nn (physical_disc src).2.1 4) (by positivity)))⟩

#print axioms delta_read
#print axioms with_history
#print axioms physical_trace
end YMCS.Torus.WilsonLoop.Marked.Ball

