import LoopMarkedGateTest

/-!
# Removing any smallness assumption on the distinguished tagged series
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
variable {J : Type} {U : TwoFields.Mixed l M J} {φ ψ₀ : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable (R₀ : J → Prop) (x : J → ℂ) (hx : disk x) (Y : Series J)

variable {d : ℕ} {A₁ : Fin n → TwoFields.Mixed l M J}
    {v : AngleSlot M → ℝ} (B : CoreForm E t v) (hv : ‖v‖ ≤ b)
    (e : AngleSlot M ↪ J) (he : ∀ i, x (e i) = v i) (clear : ∀ i, ¬ R₀ (e i))


lemma ev_real (z : ℝ) : ev x (z • Y) = (z:ℂ) * ev x Y := by
  rw [ev,ev,← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [AbsoluteSeries.scale,Complex.real_smul,mul_left_comm]

lemma partition_real (z : ℝ) :
    partition r (fun X => (z:ℂ) * φ X) = (z:ℂ) * partition r φ :=
  integral_const_mul _ _

lemma response_real (D : Modes l M → ℂ) (z : ℝ) :
    response r D (fun X => (z:ℂ) * φ X) = (z:ℂ) * response r D φ := by
  unfold response
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall (fun X => ?_))
  exact mul_left_comm _ _ _

lemma scale_into (u : Weight (TwoFields.Key l M J)) (U₁ : TwoFields.Mixed l M J)
    (s : Scale l m H) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ 2*Real.exp 8 * cost u (k • U₁) / quota s ≤ 1 := by
  let a := 2*Real.exp 8 * cost u U₁ / quota s
  have h : 1 ≤ max 1 a := le_max_left _ _
  have p := zero_lt_one.trans_le h
  refine ⟨(max 1 a)⁻¹,inv_pos.mpr p,inv_le_one_of_one_le₀ h,?_⟩
  rw [scaleCost,abs_of_pos (inv_pos.mpr p)]
  refine le_trans (le_of_eq ?_) ((inv_mul_le_iff₀ p).mpr (show a ≤ max 1 a * 1 by simp))
  unfold a
  ring

variable (g : GateTest s ε δ R₀ x A₁ U φ ψ₀ d)

include g in
theorem GateTest.scale (k : ℝ) (v : 0 < k) (w : k ≤ 1) :
    GateTest s ε δ R₀ x A₁ (k • U) (fun X => (k:ℂ) * φ X)
      (fun X => (k:ℂ) * ψ₀ X) d := by
  refine ⟨fun X => ?_,continuous_const.mul g.cont,fun X => ?_,g.inherited,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v]
    exact (mul_le_of_le_one_left (norm_nonneg _) w).trans (g.bounded X)
  · simpa only [mul_div_assoc] using (g.radial X).const_mul (k:ℂ)
  intro z hz X hX
  rw [mul_left_comm,← g.target z hz X hX,BoundMarks.value,BoundMarks.value,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [AbsoluteSeries.scale,Complex.real_smul,mul_left_comm]

#print axioms ev_real
#print axioms partition_real
#print axioms response_real
#print axioms scale_into
#print axioms GateTest.scale
end YMCS.Torus.WilsonLoop.Marked.Ball
