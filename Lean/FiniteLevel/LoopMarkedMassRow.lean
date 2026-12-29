import LoopMarkedSaturate
import LoopMarkedRayBound

/-!
# Uniform row bound from the entire signed source box, with no derivative assumption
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

include hrd in
lemma subst_norm (F : Series (AngleSlot (fine l M))) : ‖subst F L‖ ≤ ‖F‖ := by
  have h := direct_price _ le_rfl _ _ F 0 (lift_unit (rate_pos s).le le_rfl L hrd)
  apply le_trans ((boundNorm _ _).trans h)
  unfold incoming
  simp only [mul_zero,zero_mul]
  exact (ImplicitRows.flat _ _ _).le

include mv W src hb hrd f in
lemma row_bound : δ^2 * mass (loopRow W C)^2 ≤ 2*‖F‖ := by
  obtain ⟨a,d,_⟩ := physical_disc src
  let P := loopRow W C
  let X := line P (δ/ε)
  have g := line_ball P (div_pos d a).le
  have z := (Ray.piece_bound s ε 0 (subst F L) X (by intro i; simp) (high_unit src X g) 2).trans
    (subst_norm hrd F)
  have k : P X = (δ/ε * mass P) • unit 0 := saturated P (loop_jet mv W C).turns
  have e : ‖unit 0‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [unit]
  rw [(closed_jet mv W src hrd hb f X g).2,Colour.measure,norm_div,norm_neg,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_ofNat] at z
  have v : ε • loopRow W C X = (δ * mass P) • unit 0 := by
    change ε • P X = _
    rw [k,smul_smul,← mul_assoc,mul_div_cancel₀ _ a.ne']
  rw [v,norm_smul,mul_pow,e,mul_one,Real.norm_eq_abs,sq_abs,mul_pow] at z
  change δ^2 * mass P^2 ≤ _
  linarith

include mv W src hb same in
theorem uniform_mass (C : Contour (fine l M)) (ht : 0 ≤ t) :
    varianceOf W C ≤ mass (loopRow W C)^2 ∧
    mass (loopRow W C)^2 ≤
      (2*(1+(Real.exp (2*t*C.word.length)-1)^2))/δ^2 := by
  obtain ⟨L,hL⟩ := mv.coordinates (physical_disc src).1 hb same
  refine ⟨pairing_le _,(le_div_iff₀ (pow_pos (physical_disc src).2.1 2)).mpr ?_⟩
  rw [mul_comm]
  exact (row_bound mv W src hL hb (contour_read t b C)).trans
    (mul_le_mul_of_nonneg_left (full_price ht C) (by positivity))

#print axioms subst_norm
#print axioms row_bound
#print axioms uniform_mass
end YMCS.Torus.WilsonLoop.Marked.Ball

