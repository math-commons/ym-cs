import LoopMarkedClosedSeries

/-!
# One-step signed estimate for every contour with a chart-independent probe cost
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

lemma free_price (s : Scale l m H) (o : Site (fine l M)) (F : Series (AngleSlot (fine l M))) :
    allowance le_rfl (locate ∘ AnalyticHistory.tail) F o s =
      2*Real.exp 8*‖F‖/quota s := by
  unfold allowance incoming
  simp only [mul_zero,zero_mul]
  rw [ImplicitRows.flat]

include mv W src hb same

theorem measured (C : Contour (fine l M)) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D (delta W C ε) - quadratic W C ε δ‖ ≤
      2*Real.exp 8*‖contourSeries t C‖ / quota s * (High.expense δ 4 * ε^4) := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  let P₀ : Fin 0 → TwoFields.Mixed l M (AngleSlot M) := fun _ => 0
  let q₀ : Fin 0 → Site (fine l M) := fun _ => C.point
  have a := zero_lt_one.trans_le (quota_one (s:=s))
  have h (i) : incident (TwoFields.corners l M) P₀ q₀ le_rfl i ≤ quota s/2 := by
    simp [incident]
    positivity
  have k := signed_direct mv W src hL hb (contour_read t b C) P₀ le_rfl
    (rate_pos s).le q₀ C.point h
  have z : biased s P₀ E t G ε δ 0 W = signedPacket W G ε (δ/ε) := by
    funext X
    simp [biased,all_values]
  simpa only [z,free_price] using k

theorem measured_short (C : Contour (fine l M)) (ht : 0 ≤ t) (cap : t ≤ 1/2)
    (small : C.word.length * t ≤ 1/16) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D (delta W C ε) - quadratic W C ε δ‖ ≤
      (2*Real.exp 8*(1 + (8*C.word.length*t)^2) / quota s) * (High.expense δ 4 * ε^4) := by
  obtain ⟨nz,u⟩ := measured mv W src hb same C
  exact ⟨nz,u.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (contour_bound C ht cap small)
      (by positivity)) (zero_le_one.trans quota_one))
    (mul_nonneg (expense_nn (physical_disc src).2.1 4) (by positivity)))⟩

#print axioms free_price
#print axioms measured
#print axioms measured_short
end YMCS.Torus.WilsonLoop.Marked.Ball

