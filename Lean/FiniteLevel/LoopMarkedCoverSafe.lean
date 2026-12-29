import LoopMarkedCoverCost
/-!
# Exact physical dependence of the clearing threshold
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

variable {μ κ a₀ η : ℝ} (g : 0 ≤ w₁) (d₀ : 0 < δ)
    (p : 0 < β₀) (h : 1 ≤ β)

def burden (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (μ κ B₀ : ℝ) :=
  coefficient d * (3*constant l μ κ B₀ * rowFee s δ 1 w₁)

include π₁ in
lemma allowance_units (d : ℕ+) (u : 0 < i) :
    allowance l d η w₁ μ κ B₀ (rowFee s δ β₀ w₁) i =
    η * (fillUnit l d w₁ / (l.val:ℝ)^i) + burden s δ w₁ d μ κ B₀ / β := by
  rw [allowance,fill_unit _ _ _ u,unitBound,row_unit s δ β₀ w₁,← π₁.scales,
    burden]
  have y : (l.val:ℝ)^i ≠ 0 := by positivity
  rw [div_mul_eq_div_div]
  rw [show ∀ x y : ℝ, x * (l.val:ℝ)^i * (y/(l.val:ℝ)^i) = x*y from
    fun x y => by field_simp]
  ring

include π₁ h in
lemma half_discount (depth : 3*rowFee s δ 1 w₁ / 2 ≤ β) :
    3 * rowFee s δ β₀ w₁ / 2 ≤ 1 := by
  have q : β ≤ β₀ := by
    rw [← π₁.scales]
    exact le_mul_of_one_le_right (zero_le_one.trans h) (large_power l i)
  rw [row_unit s δ β₀ w₁,show ∀ x : ℝ, 3*(x/β₀)/2 = (3*x/2)/β₀ by intro x; ring]
  exact (div_le_one (lt_of_lt_of_le zero_lt_one (h.trans q))).mpr (depth.trans q)

#print axioms allowance_units
#print axioms half_discount
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

