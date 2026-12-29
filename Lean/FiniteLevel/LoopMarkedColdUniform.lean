import LoopMarkedColdWindow
/-!
# All starting points, orientations and physical sizes at one setup price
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

def UniformSquares (θ Z₀ : ℝ) :=
  ∀ (x : Site N) (j q z : Axis) (a : ℕ),
    j ≠ q → 0 < a → 2*a ≤ (N j).val → 2*a ≤ (N q).val → z ≠ j → z ≠ q →
    ∀ rev : Bool, ∀ m₁ : ℕ, 2*(m₁-1) ≤ (N z).val →
    (∑ u ∈ range m₁, ‖tubeSquare π₁ x j q z a rev Z₀ u‖) / (N z).val ≤
      4 * Real.exp θ * tailMass θ (N z).val m₁

def Cold (M : Shape) (s : Scale l m H) (δ w₁ β σ : ℝ) (d : ℕ+) (θ : ℝ) :=
  ∀ j : Axis, 4*(M j).val*squareFee s δ w₁ d σ ≤ θ*β

lemma late_cold (M : Shape) (s : Scale l m H) (δ w₁ σ : ℝ) (d : ℕ+) {θ : ℝ} (p : 0 < θ) :
    ∀ᶠ β in atTop, Cold M s δ w₁ β σ d θ := by
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_ge_atTop (4*(M j).val*squareFee s δ w₁ d σ / θ)] with β y
  exact (div_le_iff₀ p).mp y |>.trans_eq (mul_comm _ _)

theorem uniform_squares {θ Z₀ : ℝ} (h : Range s δ w₁ β σ d i) (p : 0 < σ)
    (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1) (lrg : 2 ≤ l.val)
    (out : Available π₁ d 4 w₁) (pos : 0 < Z₀)
    (paid : (∫ Y, ‖J Y‖ ∂prior M) / Z₀ ≤ 4)
    (lo : 0 ≤ θ) (hi : θ < 1) (ok : Cold M s δ w₁ β σ d θ) :
    UniformSquares π₁ θ Z₀ := by
  intro x j q z a d₀ p₀ hj hq sj sq rev m₁ half
  exact short_window π₁ x j q z a d₀ p₀ hj hq sj sq p h.1 g po hb lrg h.2.1 out
    rev half pos paid lo hi (ok j)

#print axioms UniformSquares
#print axioms late_cold
#print axioms uniform_squares
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

