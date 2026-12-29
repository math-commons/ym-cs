import LoopMarkedCoverDualWind
/-!
# The exact normalized bound on a pair of winding traces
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
    (a : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    (lrg : 2 ≤ l.val) (rp : Room s δ w₁ β d σ (offset 0 σ σ) 2 i)
    (out : Panel.Output (windPair x y j) π₁ (Panel.repeatCode d _) w₁)

include away u p h a g po hb lrg rp out in
theorem windPair_control :
    ∃ w : ∀ r s, Choice (windPair x y j).rule r s,
      Within (n:=(wind x j).word.length) (o:=(wind y j).word.length) w ∧
      Control (windPair x y j) π₁ (Panel.repeatCode d _) w w₁ (creditAt σ α) := by
  obtain ⟨v,c⟩ := windPair_multi x y j
  obtain ⟨w,t,k,g₀⟩ := unite (hσ:=u.le) _ _ _ _ (wind_reach x j σ u.le)
    (wind_reach y j σ u.le) (fun _ _ => trivial) (fun _ _ => trivial) le_rfl
    (windPair_across x y j q away u p h)
  exact ⟨w,t,from_input _ π₁ _ a g po hb w u lrg c zero_le_two k g₀ rp out⟩

#print axioms windPair_control
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

