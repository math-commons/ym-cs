import LoopMarkedFourthGram
import LoopMarkedQuartic

/-!
# The complete fourth coefficient and its connected part in physical coordinates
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


def clippedCross (P Q : Map ι) (r : ℝ) :=
  3/2 * (factor r)^2 * (pairing P Q)^2 + kurtosis r / 4 * coincident P Q

def leadingCov (W : CoreForm E t 0) (C D : Contour (fine l M)) (ε δ : ℝ) :=
  ((ε^4 * clippedCross (loopRow W C) (loopRow W D) (δ/ε) : ℝ) : ℂ)

variable (C D : Contour (fine l M))

lemma fourth_point (ε : ℝ) (X : Modes l M) :
    fourthDraw W C D ε X =
      ((ε^4 / 4 * (‖loopRow W C X‖^2 * ‖loopRow W D X‖^2) : ℝ) : ℂ) := by
  rw [fourthDraw,secondDraw,secondDraw,Colour.measure,Colour.measure,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  push_cast
  ring

include mv W

theorem fourth_trace (h : 0 < δ/ε) :
    fourthClip W C D ε δ =
      ((ε^4 / 4 * quarticGram (loopRow W C) (loopRow W D) (δ/ε) : ℝ) : ℂ) := by
  unfold fourthClip partition
  simp_rw [fourth_point]
  rw [integral_complex_ofReal,integral_const_mul]
  exact congrArg (fun w : ℝ => ((ε^4 / 4 * w : ℝ) : ℂ))
    (fourth_gram h _ _ (loop_jet mv W C).turns (loop_jet mv W D).turns)

theorem fourth_cov (h : 0 < δ/ε) :
    fourthClip W C D ε δ - quadratic W C ε δ * quadratic W D ε δ =
      leadingCov W C D ε δ := by
  rw [fourth_trace mv W C D h]
  unfold leadingCov clippedCross quarticGram quadratic
  push_cast
  ring

#print axioms fourth_point
#print axioms fourth_trace
#print axioms fourth_cov
end YMCS.Torus.WilsonLoop.Marked.Ball
