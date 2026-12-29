import LoopMarkedCoverBoxReach
/-!
# Each directional coordinate occurs at most once per half perimeter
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
variable (r s : Fin (squareLoop x j q a).word.length)

def horizontal (a k : ℕ) := k < a ∨ 2*a ≤ k ∧ k < 3*a

def directionAt (j q : Axis) (a k : ℕ) := if horizontal a k then j else q

def halfCode (a k : ℕ) : Fin 2 := if k < 2*a then 0 else 1

lemma half_eq {a r s : ℕ} (h : halfCode a r = halfCode a s) :
    r < 2*a ↔ s < 2*a := by
  unfold halfCode at h
  split_ifs at h <;> omega

lemma horizontal_inj {a r s : ℕ} (b : halfCode a r = halfCode a s) (y : horizontal a r)
    (u : horizontal a s) (e : turnX a r = turnX a s) : r = s := by
  have g := half_eq b
  unfold horizontal at y u
  unfold turnX at e
  split_ifs at e <;> omega

lemma vertical_inj {a r s : ℕ} (t : r < 4*a) (v : s < 4*a)
    (b : halfCode a r = halfCode a s) (y : ¬ horizontal a r)
    (u : ¬ horizontal a s) (e : turnY a r = turnY a s) : r = s := by
  have g := half_eq b
  unfold horizontal at y u
  unfold turnY at e
  split_ifs at e <;> omega

#print axioms half_eq
#print axioms horizontal_inj
#print axioms vertical_inj
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

