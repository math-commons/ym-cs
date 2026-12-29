import LoopMarkedLagPeriod
/-!
# The actual translate sequence has an integrable short-lag estimate in the small perimeter regime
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

variable (x y : Site N) (j q z : Axis) (a : ℕ)
    (diff : j ≠ q) (p : 0 < a) (hj : 2*a ≤ (N j).val) (hq : 2*a ≤ (N q).val)
    (sj : z ≠ j) (sq : z ≠ q) (t₀ : 0 < σ)
    (ready : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    (lrg : 2 ≤ l.val) (rp : Room s δ w₁ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 i)
    (out : Available π₁ d 4 w₁)


variable (rev : Bool) (v : AngleSlot M → ℝ) (tv : ‖v‖ ≤ b)
    {m₁ : ℕ} (half : 2*(m₁-1) ≤ (N z).val)

def squareCurve (u : ℕ) := jointRatio (Panel.single (squareLoop x j q a)) π₁
  (Panel.single (squareLoop (lagSite x z rev u) j q a)) v

include diff p hj hq sj sq t₀ ready g po hb lrg rp out tv in
theorem square_at {u : ℕ} (h : 2*u ≤ (N z).val) :
    ‖squareCurve π₁ x j q z a rev v u‖ ≤
      budgetAt (4*a+4*a) s δ w₁ β₀ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 ‖v‖ σ (N z).val u := by
  have r : u < (N z).val := by have k := (N z).pos; omega
  exact (square_lag π₁ x (lagSite x z rev u) j q z a diff p hj hq sj sq t₀ (large_side π₁ z)
    r (lagSite_dist x z rev u h).ge ready g po hb lrg rp out v tv).2

include diff p hj hq sj sq t₀ ready g po hb lrg rp out tv half in
theorem square_window {θ : ℝ} (lo : 0 ≤ θ) (hi : θ < 1)
    (small : power (4*a+4*a) s δ w₁ β₀ d ≤ θ) :
    (∑ u ∈ range m₁, ‖squareCurve π₁ x j q z a rev v u‖) / (N z).val ≤
      strength (4*a+4*a) s δ w₁ β₀ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 ‖v‖ σ * tailMass θ (N z).val m₁ := by
  have r := (N z).pos
  exact window _ _ _ _ _ _ _ _ _ _ _ _ (fun u h =>
      square_at π₁ x j q z a diff p hj hq sj sq t₀ ready g po hb lrg rp out rev v tv
        (show 2*u ≤ (N z).val by omega)) lo hi small r (by omega)

#print axioms squareCurve
#print axioms square_at
#print axioms square_window
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

