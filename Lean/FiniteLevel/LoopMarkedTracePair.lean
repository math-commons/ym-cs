import LoopMarkedCenteredPrice

/-!
# Arbitrary pairs of centered closed contours without any joining path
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

def both (C D : Contour N) (Y : Field N) :=
  centeredWord C Y * centeredWord D Y / 2

def pairSeries (t : ℝ) (C D : Contour N) :=
  (1/2:ℝ) • (series t C * series t D)

lemma both_bound (C D : Contour N) (Y : Field N) : ‖both C D Y‖ ≤ 2 := by
  rw [both,norm_div,norm_mul,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (centered_bound C Y) (centered_bound D Y) (norm_nonneg _) (by positivity))
    (by positivity : (0:ℝ) ≤ 2)).trans ?_
  norm_num

lemma both_cont (C D : Contour N) : Continuous (both C D) :=
  ((centered_cont C).mul (centered_cont D)).div_const 2

lemma both_read (t b : ℝ) (C D : Contour N) :
    FieldSeries t b (both C D) (pairSeries t C D) := by
  intro v h hv
  rw [pairSeries,map_smul,map_mul,series_read t b C v h hv,series_read t b D v h hv,
    both,Complex.real_smul]
  push_cast
  ring

lemma both_price (C D : Contour N) (ht : 0 ≤ t) :
    ‖pairSeries t C D‖ ≤ (1/2)* (charge t C * charge t D) := by
  rw [pairSeries,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (series_price C ht) (series_price D ht) (norm_nonneg _)
      (by unfold charge; positivity))) (by positivity)

include mv W

lemma both_limit (C D : Contour (fine l M)) (X : Modes l M) :
    Tendsto (fun z : ℝ => both C D (displaced W ε (z • X)) / (z:ℂ)^2)
      (𝓝[≠] 0) (𝓝 0) := by
  have u : Tendsto (fun z : ℝ => delta W D ε (z • X)) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous (fun z : ℝ => delta W D ε (z • X)) :=
      (delta_continuous W D).comp (continuous_id.smul continuous_const)
    have a := c.tendsto 0
    have e : displaced W ε 0 = 1 := by
      funext i
      rw [link_value,map_zero,smul_zero,Colour.move_zero]
      rfl
    simpa [Function.comp_def,delta,e,D.unit] using!
      a.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have p := ((centered_limit mv W C X).mul u).div_const 2
  rw [mul_zero,zero_div] at p
  refine p.congr' (Eventually.of_forall fun z => ?_)
  unfold both delta centeredWord
  ring

include src hb hrd in
theorem pair_test (C D : Contour (fine l M)) :
    ScalarTest s ε δ (subst (pairSeries t C D) L)
      (fun X => both C D (displaced W ε X)) 0 :=
  on_fiber W src hrd hb (both_read t b C D)
    (fun g Y => by rw [both,both,centered_gauge,centered_gauge])
    (by rw [both,centered_origin,zero_mul,zero_div])
    (both_bound C D) (both_cont C D) (both_limit mv W C D)

#print axioms both_read
#print axioms both_price
#print axioms both_limit
#print axioms pair_test
end YMCS.Torus.WilsonLoop.Marked.Ball

