import LoopMarkedCoverMatchWinding
/-!
# Metric coordinates on parallel offsets of a lattice plane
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

def planar (x : Site N) (j q : Axis) (r s : ℕ) := tick (tick x j r) q s

include diff in
lemma at_first (r s : ℕ) :
    planar x j q r s j = x j + r := by
  rw [planar,tick_off _ _ _ _ diff,tick_at]

include diff in
lemma at_second (r s : ℕ) :
    planar x j q r s q = x q + s := by
  rw [planar,tick_at,tick_off _ _ _ _ diff.symm]

lemma off_plane (r s : ℕ) (h : z ≠ j) (g : z ≠ q) :
    planar x j q r s z = x z := by
  rw [planar,tick_off _ _ _ _ g,tick_off _ _ _ _ h]

def width1 (x y : ℕ) := (x-y)+(y-x)

lemma small_axis {k u v : ℕ} [NeZero k] (h : 2*a ≤ k)
    (b : u ≤ a) (c : v ≤ a) (w : ZMod k) :
    (w + v - (w+u)).valMinAbs.natAbs = width1 u v := by
  have g := NeZero.pos k
  rw [add_sub_add_left_eq_sub,span_eq (by omega) (by omega),span,width1]
  omega

#print axioms at_first
#print axioms at_second
#print axioms off_plane
#print axioms small_axis
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

