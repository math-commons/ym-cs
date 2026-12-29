import LoopMarkedBasePatch
/-!
# Using the actual weighted halo and the chronology of the retained plan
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

variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    (h : Panel.path C e w₁ π₁ V T K₁ X)
variable {R : Fin i → MatrixAt n} (y : Exact C π₁ e w₁ X R)
    (u : 0 < i) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (small : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (f : Panel.history C π₁ e w₁ V T K₁ X)
variable {μ κ a₀ η : ℝ} {ub : Fin n → Axis}
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (geo : Geometry C w μ κ π₁ a₀)
    (po : 0 < b) (vl : ‖v‖ ≤ η)
    (rp : Room s δ w₁ β d μ κ B₀ i)

include a f y z hb g rp mu lrg multi b₀ geo in
theorem predict_sum :
    ‖(Real.exp (PairSum.rate C.rule R w) : ℂ) *
      (U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v)) - C.fn (π₁.back (expPoint t v))‖ ≤
    Real.exp (noisePrice n d (last d l w₁ i) (rowFee s δ β₀ w₁)
      (3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i)
      (2*n*Real.exp (-a₀)*rowFee s δ β₀ w₁) +
      (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁)) - 1 := by
  have t₀ := lt_of_lt_of_le (gain_pos s δ) a.active
  have r₀ := row_nn s a.cut (β₀:=β₀) (by rw [← π₁.scales]; positivity) g
  have cap := Room.safe π₁ g rp (η:=1) le_rfl
  rw [allowance,one_mul] at cap
  have small := half_discount π₁ rp.time rp.paid
  apply predict_patch C π₁ e g y rp.live v z hb w small f cap _ _ r₀
  · intro x
    rw [← weighted_ofFn]
    exact (Chain.charges C π₁ w mu lrg multi b₀ r₀ geo y.1 x).2
  rw [← leakage_ofFn]
  exact Chain.leak C π₁ w r₀ geo y.1


#print axioms predict_sum
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

