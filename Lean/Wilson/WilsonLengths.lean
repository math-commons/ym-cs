import WilsonCeiling
/-!
# Uniform price threshold on a fixed terminal grid, independent of history length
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



variable {I : ℕ} {θ : ℝ}

def Whole (M : Shape) (s : Scale l m H) (δ w₁ β σ : ℝ) (d : ℕ+) (I : ℕ) (θ : ℝ) :=
  ∀ j : Axis, 4*(M j).val*capFee s δ w₁ d σ I ≤ θ*β

lemma late_whole (M : Shape) (s : Scale l m H) (δ w₁ σ : ℝ)
    (d : ℕ+) (I : ℕ) (p : 0 < θ) :
    ∀ᶠ β in atTop, Whole M s δ w₁ β σ d I θ := by
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_ge_atTop (4*(M j).val*capFee s δ w₁ d σ I / θ)] with β y
  exact (div_le_iff₀ p).mp y |>.trans_eq (mul_comm _ _)

lemma Whole.cold (h : Whole M s δ w₁ β σ d I θ) : Cold M s δ w₁ β σ d θ := by
  intro j
  exact (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_right _ _))
    (by positivity : 0 ≤ 4*((M j).val:ℝ))).trans (h j)

include π₁ in
lemma Whole.pair (h : Whole M s δ w₁ β σ d I θ) (p : 0 < β)
    (j : Axis) {a : ℕ} (q : 2*a ≤ (N j).val) :
    Ceiling (4*a+4*a) s δ w₁ β₀ d σ I θ := by
  refine (mul_le_mul_of_nonneg_right (physical_length π₁ j q p) cap_nn).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  exact h j

include π₁ in
lemma Whole.one (h : Whole M s δ w₁ β σ d I θ) (p : 0 < β)
    (j : Axis) {a : ℕ} (q : 2*a ≤ (N j).val) :
    Ceiling (4*a) s δ w₁ β₀ d σ I θ := by
  have u₀ : 0 < β₀ := by rw [← π₁.scales]; positivity
  exact (h.pair π₁ p j q).short u₀ (Nat.le_add_right _ _)

#print axioms late_whole
#print axioms Whole.cold
#print axioms Whole.pair
#print axioms Whole.one
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
