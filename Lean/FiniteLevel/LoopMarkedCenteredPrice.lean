import LoopMarkedCenteredWord

/-!
# Uniform price including centering in the physical closed-trace estimate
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

def fee (s : Scale l m H) (δ : ℝ) := 2 * Real.exp 8 / quota s * High.expense δ 4

lemma fee_nonneg (s : Scale l m H) (d : 0 < δ) : 0 ≤ fee s δ :=
  mul_nonneg (div_nonneg (by positivity) (zero_le_one.trans quota_one)) (expense_nn d 4)

include src hb W hrd in
lemma ScalarTest.centered_price (test : ScalarTest s ε δ (subst F L) φ J)
    {c : ℝ} (p : ‖F‖ ≤ c) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D φ - partition (δ/ε) J‖ ≤
      fee s δ * c * ε^4 := by
  obtain ⟨z,k⟩ := test.raw W src hrd hb
  refine ⟨z,k.trans ?_⟩
  calc
    _ = fee s δ * ‖F‖ * ε^4 := by unfold fee; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left p (fee_nonneg s (physical_disc src).2.1)) (by positivity)

include mv W src hb same

theorem centered_price (C : Contour (fine l M)) (ht : 0 ≤ t) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D (delta W C ε) - quadratic W C ε δ‖ ≤
      fee s δ * charge t C * ε^4 := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  rw [← centered_integral mv W src C]
  exact (centered_test mv W src hL hb C).centered_price W src hL hb (series_price C ht)

theorem centered_mass (C : Contour (fine l M)) (ht : 0 ≤ t) :
    varianceOf W C ≤ 2 * charge t C / δ^2 := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  obtain ⟨a,d,_⟩ := physical_disc src
  let P₀ := loopRow W C
  let X := line P₀ (δ/ε)
  have g := line_ball P₀ (div_pos d a).le
  have z := (Ray.piece_bound s ε 0 (subst (series t C) L) X (by intro i; simp)
    (high_unit src X g) 2).trans ((subst_norm hL _).trans (series_price C ht))
  have k : P₀ X = (δ/ε * mass P₀) • unit 0 := saturated P₀ (loop_jet mv W C).turns
  have e : ‖unit 0‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [unit]
  rw [((centered_test mv W src hL hb C).on_box X g).2.2,secondDraw,Colour.measure,norm_div,
    norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_ofNat] at z
  have v : ε • loopRow W C X = (δ * mass P₀) • unit 0 := by
    change ε • P₀ X = _
    rw [k,smul_smul,← mul_assoc,mul_div_cancel₀ _ a.ne']
  rw [v,norm_smul,mul_pow,e,mul_one,Real.norm_eq_abs,sq_abs,mul_pow] at z
  refine (pairing_le P₀).trans ((le_div_iff₀ (pow_pos d _)).mpr ?_)
  linarith

theorem centered_unclip (C : Contour (fine l M)) (ht : 0 ≤ t) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧
    ‖traceRatio W C ε δ D - 1 + ((3/2*ε^2*varianceOf W C : ℝ) : ℂ)‖ ≤
      charge t C * (fee s δ + 64/δ^4) * ε^4 := by
  obtain ⟨nz,k⟩ := centered_price mv W src hb same C ht
  rw [delta_read W C _ nz] at k
  obtain ⟨a,d,_⟩ := physical_disc src
  have y := unclipped_price W C a d
  have u := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (centered_mass mv W src hb same C ht)
      (by norm_num : (0:ℝ) ≤ 32)) (sq_nonneg δ)) (show 0 ≤ ε^4 by positivity)
  have w := (norm_add_le _ _).trans (add_le_add k (y.trans u))
  rw [← add_assoc,sub_add_cancel] at w
  refine ⟨nz,w.trans (le_of_eq ?_)⟩
  field_simp
  ring

#print axioms ScalarTest.centered_price
#print axioms centered_price
#print axioms centered_mass
#print axioms centered_unclip
end YMCS.Torus.WilsonLoop.Marked.Ball

