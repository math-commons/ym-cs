import LoopMarkedCoverBoxEast
/-!
# The signed reverse runs shift bases by one link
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
variable (m : ℕ) (h : m < (squareLoop x j q a).word.length)

lemma reverse_position (a m b : ℕ) (v : Site N) (h : b + (m+1) = a) :
    b • v = a • v - m • v - v := by
  rw [← h,add_smul,add_smul,one_smul]
  abel

lemma top (g : 2*a ≤ m) (u : m < 3*a) :
    baseAt x (squareLoop x j q a).word m h = planar x j q (3*a-1-m) a := by
  have z := extract_side x a m _ (forward j a ++ forward q a)
    (List.replicate a (q,true)) (j,true)
    (by rfl) (by simp [forward];omega) (by simp [forward];omega) h
  rw [z,planar,tick,tick,reverse_position a (m-(a+a)) (3*a-1-m) _ (by omega)]
  simp [forward,links,edge,Links.endAt,List.sum_replicate]
  abel

lemma left (g : 3*a ≤ m) (u : m < 4*a) :
    baseAt x (squareLoop x j q a).word m h = planar x j q 0 (4*a-1-m) := by
  have z := extract_side x a m _ (forward j a ++ forward q a ++ List.replicate a (j,true))
    [] (q,true) (by simp [squareLoop,rectangle,forward])
    (by simp [forward];omega) (by simp [forward];omega) h
  rw [z,planar,tick,tick,reverse_position a (m-(a+a+a)) (4*a-1-m) _ (by omega)]
  simp [forward,links,edge,Links.endAt,List.sum_replicate]
  abel

#print axioms reverse_position
#print axioms top
#print axioms left
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

