import LoopMarkedLagTranslate
/-!
# The signed Wilson push on the whole gauge saturation of the actual terminal chart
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
def tube (M : Shape) (t b : ℝ) := {V : Field M | Reenters t b V}

lemma tube_visible (M : Shape) (t b : ℝ) : MeasurableSet (tube M t b) :=
  (enter_compact M t b).measurableSet

include π₁ in
lemma invariant : Slice.Admitted J := by
  induction π₁ with
  | start a => exact a
  | @next _ _ _ _ _ _ _ _ _ _ W _ _ _ h _ _ ih => exact W.closed ih h

include π₁ in
lemma marked_invariant (c : C.valid) :
    Slice.Admitted (U (C.mark (Laws.start N β₀ k).a)) := by
  induction π₁ with
  | start a => exact c _ a
  | @next _ _ _ _ _ _ _ _ _ _ W _ _ _ h _ _ ih => exact W.closed ih h

def readout (a₀ : ℂ) (V : Field M) :=
  let _plan := π₁
  a₀ * U (C.mark (Laws.start N β₀ k).a) V

lemma on_orbit {Y : Field M} (a₀ : ℂ) {c₀ : ℝ}
    (c : C.valid) (y : Y ∈ tube M t b)
    (h : ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      J (expPoint t v) ≠ 0 ∧ ‖a₀ * rawRatio C π₁ v‖ ≤ c₀) :
    ‖readout C π₁ a₀ Y‖ ≤ c₀ * ‖J Y‖ := by
  obtain ⟨g,v,z,k⟩ := enter_iff.mp y
  obtain ⟨q,u⟩ := h v (by simpa using z)
  rw [rawRatio,← mul_div_assoc,norm_div,k,(marked_invariant C π₁ c).inv,
    (invariant π₁).inv] at u
  rw [k,(invariant π₁).inv] at q
  exact (div_le_iff₀ (norm_pos_iff.mpr q)).mp u

#print axioms tube_visible
#print axioms invariant
#print axioms marked_invariant
#print axioms on_orbit
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

