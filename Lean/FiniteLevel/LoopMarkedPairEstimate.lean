import LoopMarkedTracePair

/-!
# Distance-free product estimate on a single signed fiber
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

def centeredPair (W : CoreForm E t 0) (C D : Contour (fine l M)) (ε : ℝ) :=
  fun X => delta W C ε X * delta W D ε X

lemma double (C D : Contour (fine l M)) (U : Modes l M → ℂ) :
    response r U (centeredPair W C D ε) =
      2 * response r U (fun X => both C D (displaced W ε X)) := by
  rw [response,response,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  unfold centeredPair both delta centeredWord
  ring

include mv W src hb same

include rt ok in
theorem pair_history (C D : Contour (fine l M)) :
    let U := biased s P E t G ε δ 0 W
    partition (δ/ε) U ≠ 0 ∧
    ‖response (δ/ε) U (centeredPair W C D ε)‖ ≤
      2 * (allowance hσ (locate ∘ AnalyticHistory.tail) (pairSeries t C D) o s *
        (High.expense δ 4 * ε^4)) := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  obtain ⟨z,k⟩ := (pair_test mv W src hL hb C D).direct W src hL hb P hσ rt q o ok
  have y : partition (δ/ε) (0:Modes l M → ℂ) = 0 := by simp [partition]
  rw [y,sub_zero] at k
  refine ⟨z,?_⟩
  rw [double,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left k (by norm_num)

theorem pair_mean (C D : Contour (fine l M)) (ht : 0 ≤ t) :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧
    ‖response (δ/ε) U (centeredPair W C D ε)‖ ≤
       fee s δ * charge t C * charge t D * ε^4 := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  obtain ⟨z,k⟩ := (pair_test mv W src hL hb C D).centered_price W src hL hb
    (both_price C D ht)
  have y : partition (δ/ε) (0:Modes l M → ℂ) = 0 := by simp [partition]
  rw [y,sub_zero] at k
  refine ⟨z,?_⟩
  rw [double,norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

#print axioms double
#print axioms pair_history
#print axioms pair_mean
end YMCS.Torus.WilsonLoop.Marked.Ball

