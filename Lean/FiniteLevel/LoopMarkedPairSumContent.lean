import LoopMarkedPairSumTensors
/-!
# Chronological Gram matrices have symmetric uniformly summable rows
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

variable {A : List (MatrixAt n)} (h : Chain C w₁ π₁ A)

lemma Row.plain {q : Fin n → Site (fine l M)} {Q : MatrixAt n} {c : ℝ}
    (h : Row σ q Q c) (hσ : 0 ≤ σ) (j : Fin n) :
    ∑ i, |Q j i| ≤ c := by
  refine (sum_le_sum ?_).trans (h j)
  intro i _
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg hσ dist_nonneg))

include h in
theorem Chain.content :
    A.length = i ∧ ∀ Q ∈ A, symmetric Q ∧ ∀ j, ∑ u, |Q j u| ≤ rowFee s δ β₀ w₁ := by
  induction π₁ generalizing A with
  | start =>
    rw [show A = [] from h]
    simp
  | next _ _ _ _ _ _ ih =>
    obtain ⟨V,W,L,D,u,_,_,p,v⟩ := h
    obtain ⟨d,q⟩ := ih v
    rw [u,List.length_cons,d]
    refine ⟨rfl,?_⟩
    intro Q a
    rcases List.mem_cons.mp a with g|g
    · rw [g]
      exact ⟨gram_symmetric _,p.plain hσ⟩
    exact q _ g

#print axioms Row.plain
#print axioms Chain.content
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

