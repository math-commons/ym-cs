import LoopMarkedCoverGrid
/-!
# Depth-uniform control of the activated site metric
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

lemma shrink {x y : ℝ} (p : 2 ≤ l.val) (g : |x-y| ≤ 12) (i : ℕ) (t : ℝ)
    (f : y = t / (l.val:ℝ)^i) :
    |x/(l.val:ℝ) - t/(l.val:ℝ)^(i+1)| ≤ 6 := by
  rw [pow_succ,div_mul_eq_div_div,← f,← sub_div,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < l.val),div_le_iff₀ (by positivity)]
  linarith only [g,show (2:ℝ) ≤ l.val by exact_mod_cast p]

include π₁ in
theorem depth_gap (p : 2 ≤ l.val) (x y : Site N) :
    |gap (π₁.sites x) (π₁.sites y) - gap x y / (l.val:ℝ)^i| ≤ 12 := by
  induction π₁ with
  | start => simp [Plan.sites]
  | @next j M β ε A G B E J U W past he sq y₀ move read ih =>
    have h := shrink p ih j _ rfl
    have y := parent_gap (past.sites x) (past.sites y)
    simp only [Plan.sites,Function.comp_apply]
    exact (abs_sub_le _ _ _).trans ((add_le_add y h).trans (by norm_num))

variable {J' : Field (fine l M) → ℂ} {U' : (Field N → ℂ) → Field (fine l M) → ℂ}
    (old : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β J' U')

theorem prefix_gap (p : 2 ≤ l.val) (j k : Fin n) :
    |distance (Panel.sites C old) j k -
      gap (C.origin j) (C.origin k) / (l.val:ℝ)^(i+1)| ≤ 6 := by
  rw [separation]
  exact shrink p (depth_gap old p (C.origin j) (C.origin k)) i _ rfl

#print axioms shrink
#print axioms depth_gap
#print axioms prefix_gap
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

