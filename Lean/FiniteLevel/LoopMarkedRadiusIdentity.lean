import LoopMarkedRadiusSolo
/-!
# The origin price without terminal variation or unpaired linear self noise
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
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {μ κ a₀ η : ℝ} {ub : Fin n → Axis}
    (a : Ready s δ β) (g : 0 ≤ w₁)
    (po : 0 < b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    {α : ℝ} (arc : Reach C w σ μ κ) (sep : Distant C w l i σ α)
    (rp : Room s δ w₁ β d μ (offset κ μ σ) B₀ i)
    (p : Control C π₁ e w w₁ (creditAt σ α))

lemma common_zero (V : Fin n → Chart M t b) :
    Ink.observed V (expPoint t 0) = 1 := by
  funext j
  rw [Ink.observed,exp_zero,(V j).one]
  rfl

include p in
lemma Control.origin : stationary C π₁ 0 = C.rule.fn 1 := by
  obtain ⟨V,_,_,_,_,f,_⟩ := p
  have data : Ink.observed V (expPoint t 0) = C.matrix (π₁.back (expPoint t 0)) := by
    funext j
    rw [Ink.observed,f.1 j]
    rfl
  rw [stationary,Family.fn,← data,common_zero]

include a g po hb mu lrg multi b₀ arc sep rp p in
theorem Control.cooled (all : ∀ j k, (w j k).claimed)
    (u : C.rule.fn 1 = 1) :
    ‖adjusted C π₁ 0 - 1‖ ≤
      Real.exp (n/β₀ * (cool s δ w₁ d μ (offset κ μ σ) B₀ / β)) - 1 := by
  have q := Control.precise C π₁ e a g po hb w mu lrg multi b₀ arc sep rp p all 0
    (by simpa only [norm_zero] using po.le)
  rw [Control.origin C π₁ e w p,u,accuracy,norm_zero,zero_mul,zero_add] at q
  exact q

#print axioms common_zero
#print axioms Control.origin
#print axioms Control.cooled
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

