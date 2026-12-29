import LoopMarkedClosedSeries

/-!
# Absolute chart price for any perimeter, with no short-word restriction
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
variable {N : Shape}

open scoped Matrix.Norms.Operator
open NormedSpace

lemma grow {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (X : B) :
    ‖exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
  rw [Real.exp_eq_exp_ℝ,← (exp_tail X).tsum_eq]
  refine tsum_of_norm_bounded (exp_tail ‖X‖) fun n => ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (by positivity)

set_option backward.isDefEq.respectTransparency false in
lemma step_price (ht : 0 ≤ t) (x : Site N) (i : Dir) :
    ‖fromAngles (fun e => MeanSeries.generator (placement N e) (t/2)) x i - 1‖ ≤
      Real.exp (2*t) - 1 := by
  have k (e : Site N × Axis) : ‖MeanSeries.generator (placement N e) (t/2)‖ ≤ 2*t :=
    (op_norm _ (gen_bound _ (by positivity))).trans (by linarith)
  rw [fromAngles]
  split
  · apply (grow _).trans
    rw [norm_neg]
    exact sub_le_sub (Real.exp_le_exp.mpr (k _)) le_rfl
  exact (grow _).trans (sub_le_sub (Real.exp_le_exp.mpr (k _)) le_rfl)

lemma product_price {B : Type} [NormedRing B] {u v : ℝ} {X Y : B}
    (a : ‖X-1‖ ≤ Real.exp u - 1) (b : ‖Y-1‖ ≤ Real.exp v - 1) :
    ‖X*Y-1‖ ≤ Real.exp (u+v) - 1 := by
  have e : X*Y-1 = (X-1)*(Y-1) + (X-1) + (Y-1) := by noncomm_ring
  rw [e,Real.exp_add]
  have h := (norm_mul_le _ _).trans (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a))
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h a)) b).trans
    (by linarith))

lemma word_price (ht : 0 ≤ t) (x : Site N) (p : List Dir) :
    ‖word (fromAngles (fun e => MeanSeries.generator (placement N e) (t/2))) x p - 1‖ ≤
      Real.exp (2*t*p.length) - 1 := by
  induction p generalizing x with
  | nil => simp [MeanSeries.word]
  | cons i p ih =>
    rw [MeanSeries.word,List.length_cons,Nat.cast_add,Nat.cast_one,show 2*t*(p.length+1) =
      2*t + 2*t*p.length by ring]
    exact product_price (step_price ht x i) (ih _)

lemma full_price (ht : 0 ≤ t) (C : Contour N) :
    ‖contourSeries t C‖ ≤ 1 + (Real.exp (2*t*C.word.length) - 1)^2 := by
  unfold contourSeries
  refine (norm_sub_le _ _).trans (add_le_add norm_one.le (quadratic_bound ?_))
  intro i j
  exact (op_entry _ _ _).trans (word_price ht C.point C.word)

#print axioms grow
#print axioms step_price
#print axioms product_price
#print axioms word_price
#print axioms full_price
end YMCS.Torus.WilsonLoop.Marked.Ball

