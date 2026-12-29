import LoopMarkedCoverResult
/-!
# Nonvanishing of the signed numerator close to a flat terminal field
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
    (geo : Geometry C w μ κ π₁ a₀) (rp : Room s δ w₁ β d μ κ B₀ i)
    (out : Panel.Output C π₁ e w₁)
    (p : Control C π₁ e w w₁ a₀) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b)
    (id₁ : C.rule.fn 1 = 1)

include p z id₁ in
theorem Control.nonzero
    (h : ceiling n i d s δ w₁ β₀ a₀ ‖v‖ < Real.log 2) :
    U (C.mark (Laws.start N β₀ k).a) (expPoint t v) ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,f⟩ := p
  have c := (f v z).2
  intro y
  rw [y,id₁,zero_div,mul_zero,zero_sub,norm_neg,norm_one] at c
  have t := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at t
  linarith

include p id₁ in
theorem Control.one (y : 0 ≤ b)
    (h : n / β₀ * physicalRate d s δ w₁ a₀ < Real.log 2) :
    U (C.mark (Laws.start N β₀ k).a) 1 ≠ 0 := by
  have x := Control.nonzero C π₁ e w p 0 (by simpa using y) id₁ (by simpa [ceiling] using h)
  rwa [exp_zero] at x

#print axioms Control.nonzero
#print axioms Control.one
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

