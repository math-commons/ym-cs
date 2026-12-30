import WSignalGauge
/-!
# The actual analytic station induces the canonical low response modulo zero energy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

variable {A₀ : Field (fine l M) → ℝ} {B₁ : Branch l M β τ A₀}
    {E₁ : Branch l M β τ (candidate i t β A₀ G)}
    {J₁ : Field (fine l M) → ℂ} {U₁ : (Field N → ℂ) → Field (fine l M) → ℂ}
    {W : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ B₁ E₁ W)
    (read : Channel s B₁ E₁ J₁ b ε δ ξ Z μ₁ H₁ hσ)
    (ht : 0 < τ) (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))

include ht mv read in
lemma transfer_station {V : ℝ → Field M} {x : Fields M}
    (h : atIdentity V (vel (asSpace x))) :
    ∃ y : Fields (fine l M),
      atIdentity (fun s => stationField E₁ read.P t (V s)) (vel (asSpace y)) ∧
      Same (q l τ i (fine l M) β) y (lowMap B₁ x) := by
  have p := (has_gate mv).pos
  let a := correction (Hue.gaugeCopy read.P) x
  have old := Inputs.solved read.built
  have z := center_move mv h old ht
  have l := rotate_velocity z a (g:=fun s =>
    fixedGauge (Hue.gaugeCopy read.P) t (decode t (V s))) (gauge_velocity h _ p)
  have e : ∀ᶠ s in 𝓝 (0:ℝ), stationField E₁ read.P t (V s) =
      rotate (fixedGauge (Hue.gaugeCopy read.P) t (decode t (V s))) (E₁.center (V s)) := by
    filter_upwards [(identity_limit h).eventually (lift_back t p)] with s hs
    rw [stationField,stationary,hs]
  refine ⟨shift a (lowLift B₁ x),?_,?_⟩
  · intro j
    refine ⟨?_,fun i k => ((l j).2 i k).congr_of_eventuallyEq ?_⟩
    · simpa only [e.self_of_nhds] using (l j).1
    filter_upwards [e] with s g using by rw [g]
  have v := (Schur.history (solved_history old)).2.1
  rw [stage read.built] at v
  exact shift_same a v

#print axioms transfer_station
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
