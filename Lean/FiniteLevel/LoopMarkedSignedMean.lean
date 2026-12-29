import LoopMarkedFiniteTilt

/-!
# Direct signed mean estimate from any scalar Wilson chart series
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

include mv W src hrd hb f rt ok

theorem signed_mean :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D (delta W C ε) - quadratic W C ε δ‖ ≤
      price s hσ o F L * (High.expense δ 4 * ε^4) := by
  obtain ⟨O₁,p⟩ := choose_first src
  have k := finite_tilt mv W hrd hb f P O₁ hσ rt q o ok p
  have z := (k 0 (by simp)).1
  exact ⟨z,from_log z (delta_continuous W C) (delta_bound W C)
    (q:=price s hσ o F L) (fun y h => (k y h).2.2)⟩

theorem signed_direct :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D (delta W C ε) - quadratic W C ε δ‖ ≤
      allowance hσ (locate ∘ AnalyticHistory.tail) F o s * (High.expense δ 4 * ε^4) := by
  obtain ⟨nz,e⟩ := signed_mean mv W src hrd hb f P hσ rt q o ok
  refine ⟨nz,e.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (expense_nn (physical_disc src).2.1 4) (by positivity)))⟩
  unfold price allowance
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans quota_one)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact direct_price _ hσ _ _ F o (lift_unit rt hσ L hrd)

#print axioms signed_mean
#print axioms signed_direct
end YMCS.Torus.WilsonLoop.Marked.Ball

