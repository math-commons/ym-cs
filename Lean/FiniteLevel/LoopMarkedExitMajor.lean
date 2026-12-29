import LoopMarkedExitUnmarked
/-!
# Measurable upper price with just one representative per terminal orbit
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

open Combined.Axial
variable (f : Field M → ℝ)

def Major := ∀ Y ∈ tube M t b,
  ∃ (g : Frames M) (v : AngleSlot M → ℝ), ‖v‖ ≤ b ∧ expPoint t v = rotate g Y ∧
    J (expPoint t v) ≠ 0 ∧ ‖adjusted C π₁ v - 1‖ ≤ f Y

def terminalCost (t b : ℝ) (J : Field M → ℂ) (f : Field M → ℝ) :=
  ∫ Y in tube M t b, f Y * ‖J Y‖ ∂prior M

theorem major_read (ok : C.valid) (h : Major C π₁ f)
    {Y : Field M} (y : Y ∈ tube M t b) :
    ‖readout C π₁ (Real.exp (selfRate C π₁)) Y - J Y‖ ≤ f Y * ‖J Y‖ := by
  obtain ⟨g,v,_,k,q,u⟩ := h Y y
  rw [adjusted,rawRatio,← mul_div_assoc,k,(marked_invariant C π₁ ok).inv,
    (invariant π₁).inv] at u
  rw [k,(invariant π₁).inv] at q
  rw [div_sub_one q,norm_div] at u
  exact (div_le_iff₀ (norm_pos_iff.mpr q)).mp u

#print axioms Major
#print axioms terminalCost
#print axioms major_read
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

