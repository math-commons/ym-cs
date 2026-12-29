import LoopMarkedBasePredict
/-!
# Observed single-contour amplitudes use their own physical counterterm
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

def stationary (v : AngleSlot M → ℝ) := C.fn (π₁.back (expPoint t v))

include a g hb mu lrg multi b₀ arc sep rp p in
theorem Control.predict_solo (all : ∀ j k, (w j k).claimed)
    (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) :
    ‖adjusted C π₁ v - stationary C π₁ v‖ ≤
      Real.exp (n/β₀ * excess s δ w₁ d μ (offset κ μ σ) B₀ (creditAt σ α)) - 1 := by
  obtain ⟨_,_,_,_,R,f,y,_⟩ := p
  have h := predict C π₁ e a g y v z hb w f mu lrg multi b₀
    (initial C π₁ w lrg mu arc sep) rp
  have t (x : Fin i) : total C.rule w (R x) = ∑ j, ∑ k, R x j k := by
    simp [by_rows C w,all]
  rw [adjusted,self_eq C π₁ (P:=R) ⟨_,y.1⟩ a.cut]
  simp_rw [PairSum.rate,t] at h
  exact h

#print axioms stationary
#print axioms Control.predict_solo
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

