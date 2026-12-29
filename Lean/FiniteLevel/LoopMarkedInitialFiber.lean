import LoopMarkedInitialTest
import LoopMarkedRayOrder

/-!
# Even-order physical test and the anchored or free price after radial identification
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
variable {ψ : Field (fine l M) → ℂ} {d : ℕ}

include W src hrd hb in
theorem initial_fiber (odd : Odd (d+1)) (read : FieldSeries t b ψ F)
    (inv : ∀ g Y, ψ (rotate g Y) = ψ Y) (base : ψ 1 = 0)
    (bounded : ∀ Y, ‖ψ Y‖ ≤ 2) (cont : Continuous ψ)
    (limit : ∀ X : Modes l M, Tendsto (fun z : ℝ =>
      ψ (displaced W ε (z • X)) / (z:ℂ)^d) (𝓝[≠] 0) (𝓝 (J X))) :
    InitialTest s ε δ (subst F L) (fun X => ψ (displaced W ε X)) J d := by
  have r := physical_disc src
  have h (Y : Modes l M) (hY : Y ∈ Gibbs.box (Free l M) (δ/ε)) :
      BoundMarks.value s ε Y 0 (subst F L) = ψ (displaced W ε Y) := by
    have k := hrd.split r.1 r.2.1 read inv (u:=0) (by simpa using hb.le) W hY
    rw [show ψ (E.center (expPoint t 0)) = 0 by rw [exp_zero,center_one,base],sub_zero] at k
    simpa only [Complex.ofReal_zero,Pi.zero_apply] using! k
  have a (X : Modes l M) (hx : X ∈ Gibbs.box (Free l M) (δ/ε)) :
      (∀ j < d, piece s ε 0 (subst F L) j X = 0) ∧ piece s ε 0 (subst F L) d X = J X := by
    apply Ray.through s ε 0 _ X (by intro i; simp) (high_unit src X hx)
    refine (limit X).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz
    rw [h _ (Ray.ball_scale X hx (by simpa using hz))]
  refine ⟨odd,fun X hx => (a X hx).1,fun X => bounded _,cont.comp ?_,
    fun X hx => ⟨h X hx,(a X hx).2⟩⟩
  · apply continuous_pi
    intro e
    simp_rw [link_value]
    exact Angular.cont_move.comp ((edgeRow W e).continuous_of_finiteDimensional.const_smul ε)

include src hb W rt ok hrd in
theorem InitialTest.direct (test : InitialTest s ε δ (subst F L) φ J d) :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D φ - partition (δ/ε) J‖ ≤
      allowance hσ (locate ∘ AnalyticHistory.tail) F o s * (High.expense δ (d+2) * ε^(d+2)) := by
  obtain ⟨nz,k⟩ := test.mean W src hb P hσ rt q o ok
  refine ⟨nz,k.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (expense_nn (physical_disc src).2.1 (d+2)) (pow_pos (physical_disc src).1 _).le))⟩
  unfold bill allowance
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (direct_price _ hσ _ _ F o (lift_unit rt hσ L hrd)) (by positivity))
    (zero_le_one.trans quota_one)

include src hb W hrd in
theorem InitialTest.raw (test : InitialTest s ε δ (subst F L) φ J d) :
    let D := signedPacket W G ε (δ/ε)
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D φ - partition (δ/ε) J‖ ≤
      2*Real.exp 8*‖F‖/quota s * (High.expense δ (d+2) * ε^(d+2)) := by
  let P₀ : Fin 0 → TwoFields.Mixed l M (AngleSlot M) := fun _ => 0
  let q₀ : Fin 0 → Site (fine l M) := fun _ => 0
  have a := zero_lt_one.trans_le (quota_one (s:=s))
  have h (i) : incident (TwoFields.corners l M) P₀ q₀ le_rfl i ≤ quota s/2 := by
    simp [incident]
    positivity
  have k := test.direct W src hrd hb P₀ le_rfl (rate_pos s).le q₀ 0 h
  have z : biased s P₀ E t G ε δ 0 W = signedPacket W G ε (δ/ε) := by
    funext X
    simp [biased,all_values]
  simpa only [z,free_price] using k

#print axioms initial_fiber
#print axioms InitialTest.direct
#print axioms InitialTest.raw
end YMCS.Torus.WilsonLoop.Marked.Ball

