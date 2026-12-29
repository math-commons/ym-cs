import LoopMarkedCoverBoxChord
/-!
# Reading the positive-link base of a slot on a signed straight run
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

def baseAt (x : Site N) (w : List Dir) (k : ℕ) (h : k < w.length) :=
  (edge ((links (1 : Field N)).endAt x (w.take k)) w[k]).1

lemma run_base (f g : List Dir) (d : Dir) {k : ℕ}
    (lo : f.length ≤ k) (hi : k < f.length + a)
    (h : k < (f ++ List.replicate a d ++ g).length) :
    baseAt x (f ++ List.replicate a d ++ g) k h =
    (edge ((links (1 : Field N)).endAt x (f ++ List.replicate (k-f.length) d)) d).1 := by
  have w : k < (f ++ List.replicate a d).length := by simpa using hi
  rw [baseAt,List.getElem_append_left w,List.getElem_append_right lo,List.getElem_replicate,
    List.take_append_of_le_length w.le,List.take_append,List.take_of_length_le lo,
    List.take_replicate,min_eq_left (by omega)]

def squareLoop (x : Site N) (j q : Axis) (a : ℕ) := rectangle x j q a a

lemma side_length : (squareLoop x j q a).word.length = 4*a := by
  simp [squareLoop,rectangle,forward]
  omega

lemma at_side (C : Contour N) (k : Fin C.word.length) :
    ColourPath.bases C k = baseAt C.point C.word k.val k.isLt := rfl

#print axioms run_base
#print axioms side_length
#print axioms at_side
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

