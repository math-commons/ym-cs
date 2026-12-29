import LoopMarkedExitDiscount
/-!
# Use a direct Gram price on the first finitely many prefixes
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

lemma early_polynomial (P : MatrixAt n) {L : ℝ} (rows : ∀ j, ∑ k, |P j k| ≤ L) :
    ‖polynomial (Panel.labels e) P‖ ≤ 2 * (n * (coefficient d*L)) := by
  have a (j : Fin n) : |P j j| ≤ L :=
    (single_le_sum (f:=fun k => |P j k|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans (rows j)
  have t (j : Fin n) :
      ‖single (Panel.labels e) j (solo (P j j))‖ ≤ coefficient d*L := by
    have k : ‖single (Panel.labels e) j (solo (P j j))‖ ≤ mass d (P j j) :=
      (self e j (P j j)).bound
    rw [packet_mass] at k
    exact k.trans (mul_le_mul_of_nonneg_left (a j) (coefficient_nn d))
  have y (j : Fin n) :
      ‖∑ k, cross (Panel.labels e) j k (P j k)‖ ≤ coefficient d*L := by
    refine (norm_sum_le _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (rows j) (coefficient_nn d)))
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [← packet_mass]
    exact cross_norm j k e _
  rw [decomposition,two_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_sum_le _ _).trans (by simpa using sum_le_sum (s:=univ) (fun j _ => t j)))
    ((norm_sum_le _ _).trans (by simpa using sum_le_sum (s:=univ) (fun j _ => y j)))

#print axioms early_polynomial
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

