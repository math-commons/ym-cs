import LoopMarkedMassRow

/-!
# Uniform physical error at fixed length and fixed chart scales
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

def perimeter (t : ℝ) (k : ℕ) := 1 + (Real.exp (2*t*k)-1)^2

lemma perimeter_mono (ht : 0 ≤ t) {k j : ℕ} (h : k ≤ j) :
    perimeter t k ≤ perimeter t j := by
  apply add_le_add_right
  refine pow_le_pow_left₀ ?_ (sub_le_sub (Real.exp_le_exp.mpr ?_) le_rfl) 2
  · exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)

include mv W src hb same in
theorem fixed_error (C : Contour (fine l M)) (ht : 0 ≤ t) {k : ℕ}
    (h : C.word.length ≤ k) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧ varianceOf W C ≤ 2 * perimeter t k / δ^2 ∧
    ‖traceRatio W C ε δ D - 1 + ((3/2*ε^2*varianceOf W C : ℝ) : ℂ)‖ ≤
      perimeter t k * (2*Real.exp 8*High.expense δ 4 + 64/δ^4) * ε^4 := by
  obtain ⟨nz,y⟩ := physical_unclipped mv W src hb same C ht
  obtain ⟨g,u⟩ := uniform_mass mv W src hb same C ht
  have d := (physical_disc src).2.1
  have p := perimeter_mono ht h
  have z : varianceOf W C ≤ 2 * perimeter t k / δ^2 :=
    (g.trans u).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left p (by positivity)) (by positivity))
  refine ⟨nz,z,y.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have q := div_le_self (show 0 ≤ 2*Real.exp 8 * perimeter t C.word.length by
    unfold perimeter; positivity) (quota_one (s:=s))
  have q₁ := q.trans (mul_le_mul_of_nonneg_left p (by positivity))
  have u₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z
    (by norm_num : (0:ℝ) ≤ 32)) (sq_nonneg δ)
  refine (add_le_add (mul_le_mul_of_nonneg_right q₁ (expense_nn d _)) u₁).trans
    (le_of_eq ?_)
  field_simp
  ring

#print axioms perimeter_mono
#print axioms fixed_error
end YMCS.Torus.WilsonLoop.Marked.Ball

