import LoopMarkedColdSetup
/-!
# Depth cancels from the contact threshold for any admissible square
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

def squareFee (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (σ : ℝ) :=
  coldFee s δ w₁ d (σ/2) (offset (2*σ) (σ/2) σ) 4 σ

include π₁ in
lemma physical_length (j : Axis) {a : ℕ} (q : 2*a ≤ (N j).val) (p : 0 < β) :
    ((4*a+4*a:ℕ):ℝ)/β₀ ≤ 4*(M j).val/β := by
  have h : (4*a+4*a:ℕ) ≤ 4*((M j).val*l.val^i) := by rw [steps π₁ j] at q; omega
  have t : ((4*a+4*a:ℕ):ℝ) ≤ 4*((M j).val*(l.val:ℝ)^i) := by exact_mod_cast h
  rw [← π₁.scales,div_le_div_iff₀ (by positivity) p]
  exact (mul_le_mul_of_nonneg_right t p.le).trans (le_of_eq (by ring))

include π₁ in
lemma threshold (d : ℕ+) (j : Axis) {a : ℕ} {θ : ℝ} (q : 2*a ≤ (N j).val) (p : 0 < β)
    (ok : 4*(M j).val*squareFee s δ w₁ d σ ≤ θ*β) :
    ((4*a+4*a:ℕ):ℝ)/β₀ * squareFee s δ w₁ d σ ≤ θ := by
  refine (mul_le_mul_of_nonneg_right (physical_length π₁ j q p)
    (cold_nn _ _ _ _ _ _ _ _)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  exact ok

#print axioms squareFee
#print axioms physical_length
#print axioms threshold
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

