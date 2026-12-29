import LoopMarkedCoverMatchAvailable
/-!
# No contour price in the conditional quotient of two parallel windings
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
    (out : Available π₁ d 2 w₁)

include away u p h a g po hb lrg rp out in
theorem wind_triple :
    ∃ w, Triplet (Panel.single (wind x j)) π₁ (Panel.single (wind y j))
      circle circle w d w₁ (creditAt σ α) := by
  haveI nz (x : Site N) : NeZero (wind x j).word.length := ⟨by
    rw [wind_length]
    exact (N j).pos.ne'⟩
  rw [show (2:ℝ) = 1+1 by norm_num] at rp out
  exact assemble _ π₁ _ circle circle (wind_reach x j σ u.le) (wind_reach y j σ u.le)
    (fun _ _ => trivial) (fun _ _ => trivial) le_rfl g a po hb lrg u
    zero_le_one zero_le_one (wind_multi x j) (wind_multi y j)
    (single_valid _) (single_valid _) (windPair_across x y j q away u p h) rp out

include away u p h a g po hb lrg rp out in
theorem wind_quotient (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b)
    (r : ceiling (N j).val i d s δ w₁ β₀ (creditAt σ α) ‖v‖ < Real.log 2) :
    ‖relative (Panel.single (wind x j)) π₁ (Panel.single (wind y j)) v - 1‖ ≤
    spreadCost (ceiling (N j).val i d s δ w₁ β₀ (creditAt σ α) ‖v‖)
      (ceiling (N j).val i d s δ w₁ β₀ (creditAt σ α) ‖v‖) := by
  obtain ⟨w,t⟩ := wind_triple π₁ x y j q away u p h a g po hb lrg rp out
  have c := Triplet.relative_close _ π₁ _ v z a.cut circle circle w
    (identity_single _) (identity_single _) t
    (by rw [wind_length]; exact r) (by rw [wind_length]; exact r)
  simpa only [wind_length] using c

#print axioms wind_triple
#print axioms wind_quotient
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

