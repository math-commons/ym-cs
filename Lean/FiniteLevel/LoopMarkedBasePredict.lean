import LoopMarkedBaseRate
/-!
# The full signed estimate around the stationary Wilson product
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
theorem predict :
    ‖(Real.exp (PairSum.rate C.rule R w) : ℂ) * rawRatio C π₁ v -
      C.fn (π₁.back (expPoint t v))‖ ≤ Real.exp
      (n / β₀ * excess s δ w₁ d μ κ B₀ a₀) - 1 := by
  have x := predict_sum C π₁ e a g y v z hb w f mu lrg multi b₀ geo rp
  exact x.trans (sub_le_sub (Real.exp_le_exp.mpr
    (noise_bound π₁ e g a.cut rp.time b₀ rp.live μ κ a₀)) le_rfl)

#print axioms predict
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

