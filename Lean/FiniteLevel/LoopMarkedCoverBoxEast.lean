import LoopMarkedCoverBoxRun
/-!
# The two positively oriented sides of the square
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

lemma extract_side (w : List Dir) (f g : List Dir) (d : Dir)
    (e : w = f ++ List.replicate a d ++ g)
    (lo : f.length ≤ m) (hi : m < f.length + a) (h : m < w.length) :
    baseAt x w m h =
    (edge ((links (1 : Field N)).endAt x (f ++ List.replicate (m-f.length) d)) d).1 := by
  subst w
  exact run_base x a f g d lo hi h

lemma bottom (u : m < a) :
    baseAt x (squareLoop x j q a).word m h = planar x j q m 0 := by
  have z := extract_side x a m _ [] (forward q a ++
    List.replicate a (j,true) ++ List.replicate a (q,true)) (j,false)
    (by simp [squareLoop,rectangle,forward]) (Nat.zero_le _) (by simpa using u) h
  simpa [planar,tick,links,edge,Links.endAt,List.sum_replicate] using z

lemma right (g : a ≤ m) (u : m < 2*a) :
    baseAt x (squareLoop x j q a).word m h = planar x j q a (m-a) := by
  have z := extract_side x a m _ (forward j a) (List.replicate a (j,true) ++
    List.replicate a (q,true)) (q,false)
    (by simp [squareLoop,rectangle,forward]) (by simpa [forward] using g)
    (by simp [forward];omega) h
  simpa [planar,tick,forward,links,edge,Links.endAt,List.sum_replicate,add_assoc] using z

#print axioms extract_side
#print axioms bottom
#print axioms right
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

