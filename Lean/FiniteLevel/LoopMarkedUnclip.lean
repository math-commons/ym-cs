import LoopMarkedAverageTrace

/-!
# Exact physical one-step inequality in the unit-variance Schur convention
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

def varianceOf (W : CoreForm E t 0) (C : Contour (fine l M)) :=
  pairing (loopRow W C) (loopRow W C)

lemma variance_nonneg (C : Contour (fine l M)) : 0 ≤ varianceOf W C := by
  exact sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma unclipped_price (C : Contour (fine l M)) (a : 0 < ε) (b : 0 < δ) :
    ‖quadratic W C ε δ + ((3/2*ε^2*varianceOf W C : ℝ) : ℂ)‖ ≤
      (32*varianceOf W C/δ^2) * ε^4 := by
  have v := variance_nonneg W C
  have k := covariance_loss (div_pos b a) ε δ a b rfl
  have h : quadratic W C ε δ + ((3/2*ε^2*varianceOf W C : ℝ) : ℂ) =
      (((1 - factor (δ/ε))*(3/2*ε^2*varianceOf W C) : ℝ) : ℂ) := by
    unfold quadratic varianceOf
    push_cast
    ring
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (show 0 ≤ 3/2*ε^2*varianceOf W C by positivity)]
  exact (mul_le_mul_of_nonneg_right k (by positivity)).trans (le_of_eq (by ring))

include mv W src hb same in
theorem physical_unclipped (C : Contour (fine l M)) (ht : 0 ≤ t) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧
    ‖traceRatio W C ε δ D - 1 + ((3/2*ε^2*varianceOf W C : ℝ) : ℂ)‖ ≤
      (2*Real.exp 8*(1+(Real.exp (2*t*C.word.length)-1)^2)/quota s * High.expense δ 4
        + 32*varianceOf W C/δ^2) * ε^4 := by
  obtain ⟨nz,k⟩ := physical_trace mv W src hb same C ht
  have d := unclipped_price W C (physical_disc src).1 (physical_disc src).2.1
  refine ⟨nz,?_⟩
  rw [add_mul,mul_assoc _ (High.expense δ 4)]
  refine le_trans ?_ (add_le_add k d)
  convert norm_add_le (traceRatio W C ε δ (signedPacket W G ε (δ/ε)) - 1 - quadratic W C ε δ)
    (quadratic W C ε δ + ((3/2*ε^2*varianceOf W C : ℝ) : ℂ)) using 1
  congr 1
  abel

#print axioms variance_nonneg
#print axioms unclipped_price
#print axioms physical_unclipped
end YMCS.Torus.WilsonLoop.Marked.Ball

