import WilsonWord
/-!
# Deterministic quadratic estimate through all actual stationary inversions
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



open scoped Matrix.Norms.L2Operator

include e in
lemma terminal_entries (p : 0 < b) (u : 0 < i) (v : AngleSlot M → ℝ) (y : ‖v‖ ≤ b)
    (out : Panel.Output C π₁ e w₁) (j : Fin n) :
    ‖C.matrix (π₁.back (expPoint t v)) j - 1‖ ≤ 4*(‖v‖*reduced l w₁ (i-1)) := by
  obtain ⟨V,_,_,_,f,_⟩ := out
  have data : Ink.observed V (expPoint t v) = C.matrix (π₁.back (expPoint t v)) := by
    funext k
    rw [Ink.observed,f.1 k]
    rfl
  rw [← data]
  exact entry_op _ _ (real_radial C π₁ e f.2.1 p u v y j)

theorem station_estimate (P : Contour N) (e : Fin r ≃ Fin (4*P.word.length) × Fin d.val)
    (p : 0 < b) (u : 0 < i) (v : AngleSlot M → ℝ) (y : ‖v‖ ≤ b)
    (out : Panel.Output (Panel.single P) π₁ e w₁) :
    ‖stationary (Panel.single P) π₁ v - 1‖ ≤
      (P.word.length * (4*(‖v‖*reduced l w₁ (i-1))))^2 / 2 := by
  let Y := π₁.back (expPoint t v)
  let D := (Panel.single P).matrix Y
  have f : (List.ofFn D).prod = (P.hol Y).val := ColourPath.pieces_along P.point P.word Y
  have r := telescoped D _ (fun _ => (Ink.unit_norm _).le)
    (terminal_entries _ π₁ e p u v y out)
  rw [f] at r
  rw [stationary,Panel.single_fn,quadratic_trace]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) r 2) (by norm_num)

#print axioms terminal_entries
#print axioms station_estimate
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
