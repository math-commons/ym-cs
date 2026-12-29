import LoopMarkedQuarticTest

/-!
# Sixth-order error in the actual centered pair integral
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

def sixth (s : Scale l m H) (δ : ℝ) := 2 * Real.exp 8 / quota s * High.expense δ 6

lemma sixth_nonneg (s : Scale l m H) (d : 0 < δ) : 0 ≤ sixth s δ :=
  mul_nonneg (div_nonneg (by positivity) (zero_le_one.trans quota_one)) (expense_nn d 6)

include mv W src hb same

include rt ok in
theorem quartic_history (C D : Contour (fine l M)) :
    let U := biased s P E t G ε δ 0 W
    partition (δ/ε) U ≠ 0 ∧
    ‖response (δ/ε) U (centeredPair W C D ε) - fourthClip W C D ε δ‖ ≤
      2 * (allowance hσ (locate ∘ AnalyticHistory.tail) (pairSeries t C D) o s *
        (High.expense δ 6 * ε^6)) := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  obtain ⟨z,k⟩ := (quartic_test mv W src hL hb C D).direct W src hL hb P hσ rt q o ok
  refine ⟨z,?_⟩
  rw [double,← half_draw,← mul_sub,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left k (by norm_num)

theorem quartic_mean (C D : Contour (fine l M)) (ht : 0 ≤ t) :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧
    ‖response (δ/ε) U (centeredPair W C D ε) - fourthClip W C D ε δ‖ ≤
       sixth s δ * charge t C * charge t D * ε^6 := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  obtain ⟨z,k⟩ := (quartic_test mv W src hL hb C D).raw W src hL hb
  refine ⟨z,?_⟩
  rw [double,← half_draw,← mul_sub,norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have y := mul_le_mul_of_nonneg_left (both_price C D ht)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sixth_nonneg s (physical_disc src).2.1))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ ε^6)).trans
    (le_of_eq (by ring)))
  unfold sixth
  norm_num
  ring

#print axioms sixth_nonneg
#print axioms quartic_history
#print axioms quartic_mean
end YMCS.Torus.WilsonLoop.Marked.Ball
