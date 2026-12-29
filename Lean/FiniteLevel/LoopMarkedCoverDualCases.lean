import LoopMarkedCoverDualMerge
/-!
# Each merged slot pair belongs to one of the two traces or crosses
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

variable {o : ℕ} (D : Panel.Family N o) {μ κ α : ℝ}
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (z : ∀ j k : Fin o, Choice D.rule j k)
    (sp : Reach C w σ μ κ) (sq : Reach D z σ μ κ)
    (cw : ∀ j k, (w j k).claimed) (cz : ∀ j k, (z j k).claimed)
    (bound : μ ≤ σ) (ok : 0 ≤ κ)

include sp sq cw cz bound hσ in
lemma both (j k : Fin (n+o)) :
    localCase (C.combine D) σ μ κ j k (sameHalf n j k) := by
  induction j using Fin.addCases <;> induction k using Fin.addCases
  · apply Interior.member _ (left_side C D w sp cw _ _)
    simp [sameHalf]
  · apply exterior (hσ:=hσ) _ bound sp.1
    simp [sameHalf]
  · apply exterior (hσ:=hσ) _ bound sp.1
    simp [sameHalf]
  apply Interior.member _ (right_side C D z sq cz _ _)
  simp [sameHalf]

lemma Across.separates (g : Across C D l i σ α) (j k : Fin (n+o))
    (c : ¬sameHalf n j k) :
    α ≤ σ*gap ((C.combine D).origin j) ((C.combine D).origin k) / (l.val:ℝ)^i := by
  induction j using Fin.addCases <;> induction k using Fin.addCases
  · exact (c (by simp [sameHalf])).elim
  · rw [origin_left,origin_right]
    exact g.2 _ _
  · rw [origin_right,origin_left,gap,dist_comm]
    exact g.2 _ _
  exact (c (by simp [sameHalf])).elim

#print axioms both
#print axioms Across.separates
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

