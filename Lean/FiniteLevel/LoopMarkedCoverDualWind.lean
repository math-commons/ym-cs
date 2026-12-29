import LoopMarkedCoverDualCombined
/-!
# Two parallel noncoincident winding loops with arbitrary origins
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

variable (x y : Site N) (j q : Axis) (away : q ≠ j) (u : 0 < σ)
    {α : ℝ} (p : 0 < α)
    (h : α ≤ σ * ((y q-x q).valMinAbs.natAbs:ℝ) / (l.val:ℝ)^i)

def windPair (x y : Site N) (j : Axis) :=
  (Panel.single (wind x j)).combine (Panel.single (wind y j))

lemma windPair_fn (U : Field N) :
    (windPair x y j).fn U = (wind x j).value U * (wind y j).value U := by
  rw [windPair,combine_fn,single_fn,single_fn]

lemma windPair_valid : (windPair x y j).valid :=
  combine_valid _ _ (single_valid _) (single_valid _)

lemma windPair_multi : ∃ v, Multiplicity (windPair x y j).origin v 2 := by
  have z := combine_count _ _ (wind_multi x j) (wind_multi y j)
  rw [show (1:ℝ)+1 = 2 by norm_num] at z
  exact ⟨_,z⟩

include away u p h in
theorem windPair_across :
    Across (Panel.single (wind x j)) (Panel.single (wind y j)) l i σ α := by
  refine ⟨p,?_⟩
  intro r s
  refine h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ u.le) (by positivity))
  change _ ≤ gap (ColourPath.bases (wind x j) r) (ColourPath.bases (wind y j) s)
  rw [wind_link,wind_link]
  have a := gap_axis (tick x j r.val) (tick y j s.val) q
  rwa [tick_off _ _ _ _ away,tick_off _ _ _ _ away] at a

#print axioms windPair_fn
#print axioms windPair_valid
#print axioms windPair_multi
#print axioms windPair_across
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

