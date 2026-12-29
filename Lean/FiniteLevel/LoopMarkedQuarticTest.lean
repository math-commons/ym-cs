import LoopMarkedInitialFiber
import LoopMarkedConnectedTrace

/-!
# The true fourth-order coefficient of a pair of closed Wilson traces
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

def fourthDraw (W : CoreForm E t 0) (C D : Contour (fine l M)) (ε : ℝ) (X : Modes l M) :=
  secondDraw W C ε X * secondDraw W D ε X

def fourthClip (W : CoreForm E t 0) (C D : Contour (fine l M)) (ε δ : ℝ) :=
  partition (δ/ε) (fourthDraw W C D ε)

lemma half_draw (C D : Contour (fine l M)) :
    (2:ℂ) * partition (δ/ε) (fun X => fourthDraw W C D ε X / 2) = fourthClip W C D ε δ := by
  unfold fourthClip partition
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  ring

include mv W

lemma quartic_limit (C D : Contour (fine l M)) (X : Modes l M) :
    Tendsto (fun z : ℝ => both C D (displaced W ε (z • X)) / (z:ℂ)^4)
      (𝓝[≠] 0) (𝓝 (fourthDraw W C D ε X / 2)) := by
  have h := ((centered_limit mv W C X).mul (centered_limit mv W D X)).div_const 2
  refine h.congr' (Eventually.of_forall fun z => ?_)
  unfold both
  rw [div_mul_div_comm,← pow_add]
  ring

include src hb hrd in
theorem quartic_test (C D : Contour (fine l M)) :
    InitialTest s ε δ (subst (pairSeries t C D) L)
      (fun X => both C D (displaced W ε X)) (fun X => fourthDraw W C D ε X / 2) 4 :=
  initial_fiber W src hrd hb (by exact ⟨2,rfl⟩) (both_read t b C D)
    (fun g Y => by rw [both,both,centered_gauge,centered_gauge])
    (by rw [both,centered_origin,zero_mul,zero_div])
    (both_bound C D) (both_cont C D) (quartic_limit mv W C D)

#print axioms half_draw
#print axioms quartic_limit
#print axioms quartic_test
end YMCS.Torus.WilsonLoop.Marked.Ball
