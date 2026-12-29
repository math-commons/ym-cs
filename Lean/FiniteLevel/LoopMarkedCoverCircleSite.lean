import LoopMarkedCoverCircleAxis
/-!
# The cyclic site map for a straight winding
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

def tick (x : Site N) (j : Axis) (k : ℕ) := x + k • Pi.single j 1

lemma tick_at (x : Site N) (j : Axis) (k : ℕ) :
    tick x j k j = x j + k := by
  simp [tick,nsmul_eq_mul]

lemma tick_off (x : Site N) (j u : Axis) (k : ℕ) (h : u ≠ j) :
    tick x j k u = x u := by
  simp [tick,Pi.single_eq_of_ne h]

lemma tick_diff (x : Site N) (j : Axis) {m n : ℕ} (g : m < (N j).val) (h : n < (N j).val) :
    gap (tick x j m) (tick x j n) = (span (N j).val m n : ℝ) := by
  rw [gap_eq,sum_eq_single_of_mem j (mem_univ j)]
  · rw [tick_at,tick_at,add_sub_add_left_eq_sub,span_eq h g,
      show span (N j).val n m = span (N j).val m n by unfold span; omega]
  intro i _ z
  rw [tick_off _ _ _ _ z,tick_off _ _ _ _ z,sub_self]
  simp

lemma tick_inj (x : Site N) (j : Axis) {m n : ℕ} (g : m < (N j).val) (h : n < (N j).val)
    (y : (tick x j m j).val = (tick x j n j).val) : m = n := by
  have z := ZMod.val_injective _ y
  rw [tick_at,tick_at,add_right_inj] at z
  exact (ZMod.val_natCast_of_lt g).symm.trans ((congrArg ZMod.val z).trans (ZMod.val_natCast_of_lt h))

#print axioms tick_at
#print axioms tick_off
#print axioms tick_diff
#print axioms tick_inj
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

