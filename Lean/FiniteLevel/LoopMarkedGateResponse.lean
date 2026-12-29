import LoopMarkedGateRead

/-!
# Reading the signed response as one coefficient in the analytic error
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


variable {f D : (ι → T) → ℂ} {u : ℂ}

include hx in
theorem gate_response (nz : partition r D ≠ 0) (cont : Continuous f) (bd : ∀ X, ‖f X‖ ≤ 2)
    (read : ∀ z : ℝ, |z| ≤ 1 → (z:ℂ)*u + ev (gate R₀ z x) Y = logTilt r D f z) :
    ev x (singleHit R₀ Y) = response r D f - u := by
  have q := ((log_derivative nz cont bd).tendsto_slope_zero).sub_const u
  have at₀ : ev (gate R₀ 0 x) Y = logTilt r D f 0 := by
    simpa using read 0 (by simp)
  refine tendsto_nhds_unique (gate_derivative R₀ x hx Y) (q.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z h₁ h₂
  have c : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show z ≠ 0 from h₁)
  simp only [zero_add,Complex.real_smul,Complex.ofReal_inv,← read z (by simpa using h₂),at₀]
  field_simp
  ring

#print axioms gate_response
end YMCS.Torus.WilsonLoop.Marked.Ball
