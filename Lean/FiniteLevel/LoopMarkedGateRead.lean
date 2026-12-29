import LoopMarkedGateJet

/-!
# Exact one-letter derivative of a whole anchored series on the closed polydisk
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


include hx in
lemma quotient_eval (z : ℝ) (hz : |z| ≤ 1) :
    ∑' m, quotient R₀ x Y z m = (z:ℂ)⁻¹ * (ev (gate R₀ z x) Y - ev (gate R₀ 0 x) Y) := by
  have a (u : J → ℂ) (hu : disk u) :
      Summable (fun m => Occurrence.power u m * AbsoluteSeries.entry m Y) :=
    Summable.of_norm_bounded (absolute Y).1
      (fun m => Evaluation.bounded (Occurrence.character _ hu) m Y)
  have h₀ : disk (gate R₀ 0 x) := by simpa using gate_disk R₀ x hx (z:=0) (by simp)
  rw [ev,ev,← (a _ (gate_disk R₀ x hx hz)).tsum_sub (a _ h₀),← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [gate_power,gate_power,quotient,earn]
  ring

include hx in
theorem gate_derivative :
    Tendsto (fun z : ℝ => (z:ℂ)⁻¹ * (ev (gate R₀ z x) Y - ev (gate R₀ 0 x) Y))
      (𝓝[≠] 0) (𝓝 (ev x (singleHit R₀ Y))) := by
  have h : ∀ᶠ z : ℝ in 𝓝[≠] 0, |z| ≤ 1 :=
    by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz
      simpa using hz
  refine Tendsto.congr' (h.mono fun z hz => quotient_eval R₀ x hx Y z hz) ?_
  exact tendsto_tsum_of_dominated_convergence (f:=quotient R₀ x Y) (absolute Y).1
    (quotient_limit R₀ x Y) (h.mono fun z hz => quotient_control R₀ x hx Y hz)

#print axioms quotient_eval
#print axioms gate_derivative
end YMCS.Torus.WilsonLoop.Marked.Ball
