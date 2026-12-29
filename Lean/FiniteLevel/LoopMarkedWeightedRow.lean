import LoopMarkedWeightedPulse

/-!
# Positive spatial rates for the original displacement frame, without the orbit lift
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

open YMCS.HighForm.Series YMCS.RowSubstitution
variable {ρ γ L₀ : ℝ} (v : Moment (Slice.anchor l M) (HighForm.root W.symm) γ L₀)
    (a : 2*σ ≤ γ) (r₀ : 0 < ρ) (room : ρ * L₀ ≤ 1)

variable {J : Type} (p : J → Point (fine l M) 1)

lemma marked_letter (x : Site (fine l M)) (j : Free l M) (k : Axis) (c : ℝ) :
    cost (w (TwoFields.mark p) (angleRate l hσ) {locate x})
      (MeanSeries.letter (Sum.inl (j,k)) (c:ℂ)) =
      Real.exp (2*σ * dist (scaledSite l x) (Slice.anchor l M j)) * |c| := by
  rw [MeanSeries.letter,atomCost,Slice.anchor,scaledSite,scaledSite,
    Ward.Path.scaled (by positivity),← mul_assoc]
  simp [w,TwoFields.mark,markAt,Finsupp.support_single,Metric.diam_pair]

include mv W v a r₀ room

theorem weighted_raw :
    UnitRows (TwoFields.corners l M) hσ
      (locate ∘ AnalyticHistory.tail) (rawRow W ρ) := by
  rintro ⟨e,k⟩
  unfold rawRow
  refine (sumCost _ _ _).trans ?_
  simp only [Function.comp_apply,AnalyticHistory.tail,marked_letter hσ (TwoFields.corners l M)]
  by_cases he : Slice.marked l M e
  · have y : scalar (rows (edgeRow W e)) = 0 := by
      ext
      simp [scalar,rows,edgeRow,he]
    simp [y]
  let i : Free l M := ⟨e,he⟩
  have b := (mul_le_mul_of_nonneg_left (weighted_pulse mv W v i) r₀.le).trans room
  rw [mul_sum] at b
  refine le_trans (sum_le_sum fun j _ => ?_) b
  rw [edgeRow,dif_neg he,abs_mul,abs_of_pos r₀]
  have g := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right a
    (dist_nonneg (x:=Slice.anchor l M i) (y:=Slice.anchor l M j)))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right g (abs_nonneg _)) r₀.le

#print axioms marked_letter
#print axioms weighted_raw
end YMCS.Torus.WilsonLoop.Marked.Ball
