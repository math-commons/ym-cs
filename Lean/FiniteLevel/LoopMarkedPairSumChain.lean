import LoopMarkedPairSumFee
/-!
# The actual tangent Gram matrix sequence, coarsest step first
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

abbrev MatrixAt (n : ℕ) := Fin n → Fin n → ℝ

def Chain (w₁ : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
    List (MatrixAt n) → Prop
  | _,_,_,_,_, .start _, A => A = []
  | _,_,_,_,_, .next (M := M) (E := E) (ε := ε) old _ _ _ _ _, A =>
    ∃ (V₀ : Fin n → Chart (fine l M) t b) (W : CoreForm E t 0)
      (L : Fin n → Model l M ε δ) (R' : List (MatrixAt n)),
      A = gram L :: R' ∧
      (∀ j, (V₀ j).value = (C.linear t b j).value ∘ old.back) ∧
      (∀ j, Chart.Fits W (V₀ j) (L j)) ∧
      Row σ (Panel.sites C old) (gram L) (rowFee s δ β₀ w₁) ∧
      Chain w₁ old R'

lemma assemble_zero (r : ℕ) :
    Ink.assemble (0 : Fin r → Series (Fin r)) = 0 := by
  have a : (fun i : Fin r => touch {i} (0 : Series (Fin r))) = 0 := by
    funext i
    rw [touch,cut_blank,sub_zero,Pi.zero_apply]
  rw [← a]
  exact Ink.recover _ (by rw [ev_eq _ (by intro; simp),map_zero])

#print axioms Chain
#print axioms assemble_zero
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

