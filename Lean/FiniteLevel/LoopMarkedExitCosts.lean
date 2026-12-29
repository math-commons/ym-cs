import LoopMarkedExitPrefix
/-!
# Record each actual rejection before any later integrations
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

open Combined.Axial
variable (a : ℕ → ℝ)

def FundedPrefixes (a : ℕ → ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → Prop
  | _,_,_,_,_,.start _ => True
  | _,_,_,_,_,.next (i:=j) old .. =>
    FundedPrefixes a old ∧ CoversRatio C old (a j)

def firstCost (a : ℕ → ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → ℝ
  | _,_,_,_,_,.start _ => 0
  | _,_,_,_,_,.next (i:=j) (W:=W) (J:=Y) old _ _ h _ _ =>
    firstCost a old + a j * unsigned ((restrictTo W t b).cut.fail h) (clip t b j Y)

def markedInput (β₀ : ℝ) (k : ℤ) := totalIntegral (C.mark (Laws.start N β₀ k).a)

def reached :=
  totalIntegral (clip t b i (inserted C π₁))

lemma exit_nonneg (h : ∀ j, 0 ≤ a j) : 0 ≤ firstCost a π₁ := by
  induction π₁ with
  | start => exact le_rfl
  | next _ _ _ _ _ _ ih =>
    rw [firstCost]
    exact add_nonneg ih (mul_nonneg (h _) (unsigned_nn _ _))

#print axioms FundedPrefixes
#print axioms firstCost
#print axioms exit_nonneg
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

