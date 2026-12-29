import LoopMarkedGateResponse

/-!
# Physical tests linear in one external tag, with completely general inherited spectators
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


structure GateTest (s : Scale l m H) (ε δ : ℝ) (R₀ : J → Prop) (x : J → ℂ)
    (A₁ : Fin n → TwoFields.Mixed l M J) (U : TwoFields.Mixed l M J)
    (φ ψ₀ : Modes l M → ℂ) (d : ℕ) : Prop where
  bounded : ∀ X, ‖φ X‖ ≤ 2
  cont : Continuous φ
  radial : ∀ X, Tendsto (fun z : ℝ => φ (z • X) / (z:ℂ)^d) (𝓝[≠] 0) (𝓝 (ψ₀ X))
  inherited : ∀ z : ℝ, |z| ≤ 1 → ∀ X ∈ Gibbs.box (Free l M) (δ/ε),
    all_values s A₁ ε (gate R₀ z x) X = all_values s A₁ ε x X
  target : ∀ z : ℝ, |z| ≤ 1 → ∀ X ∈ Gibbs.box (Free l M) (δ/ε),
    BoundMarks.value s ε X (gate R₀ z x) U = (z:ℂ)*φ X

variable (g : GateTest s ε δ R₀ x A₁ U φ ψ₀ d)
include g

include hx src in
lemma GateTest.leading (z : ℝ) (hz : |z| ≤ 1) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    (∀ j < d, piece s ε (gate R₀ z x) U j X = 0) ∧
      piece s ε (gate R₀ z x) U d X = (z:ℂ)*ψ₀ X := by
  apply Ray.through s ε _ U X (gate_disk R₀ x hx hz) (high_unit src X hX)
  refine ((g.radial X).const_mul (z:ℂ)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with y hy
  rw [g.target z hz _ (Ray.ball_scale X hX (by simpa using hy)),mul_div_assoc]

include src hx in
lemma GateTest.main (z : ℝ) (hz : |z| ≤ 1) :
    partition (δ/ε) (piece s ε (gate R₀ z x) U d) = (z:ℂ)*partition (δ/ε) ψ₀ := by
  have a := div_pos (physical_disc src).2.1 (physical_disc src).1
  unfold partition
  rw [← integral_const_mul]
  refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure T) a).full.mono ?_)
  intro X hX
  exact (g.leading src R₀ x hx z hz X hX).2

#print axioms GateTest.leading
#print axioms GateTest.main
end YMCS.Torus.WilsonLoop.Marked.Ball
