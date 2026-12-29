import LoopMarkedCoverMatchDistance
/-!
# The conditional quotient has no perimeter counterterm, even at finite depth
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

variable {o : ℕ} (D : Panel.Family N o)
    {P : Fin i → MatrixAt n} {Q : Fin i → MatrixAt o} {R : Fin i → MatrixAt (n+o)}

def relative (v : AngleSlot M → ℝ) :=
  rawRatio (C.combine D) π₁ v / (rawRatio C π₁ v * rawRatio D π₁ v)

lemma relative_cancel (v : AngleSlot M → ℝ) :
    relative C π₁ D v = jointRatio C π₁ D v / (adjusted C π₁ v * adjusted D π₁ v) := by
  let a := (Real.exp (selfRate C π₁) : ℂ)
  let y := (Real.exp (selfRate D π₁) : ℂ)
  rw [relative,jointRatio,adjusted,adjusted,mul_mul_mul_comm a _ y]
  exact (mul_div_mul_left _ _ (mul_ne_zero
    (show a ≠ 0 from Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (show y ≠ 0 from Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))).symm

lemma additive (d : ℕ+) (s : Scale l m H) (δ w₁ β₀ a η : ℝ) (i n o : ℕ) :
    ceiling (n+o) i d s δ w₁ β₀ a η =
    ceiling n i d s δ w₁ β₀ a η + ceiling o i d s δ w₁ β₀ a η := by
  unfold ceiling
  push_cast
  ring

def spreadCost (A B : ℝ) := (2*(Real.exp (A+B)-1)) / ((2-Real.exp A)*(2-Real.exp B))

#print axioms relative_cancel
#print axioms additive
#print axioms spreadCost
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

