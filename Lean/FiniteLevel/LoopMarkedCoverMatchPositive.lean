import LoopMarkedCoverMatchSplit
/-!
# The solo rate is the sum of nonnegative total tangent squares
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

lemma sum_gram (L : Fin n → Model l M ε δ) :
    (∑ j, ∑ k, gram L j k) =
      ε^2 * ∑ x, (∑ j, Ball.scalar (Ball.rows (L j).p) x)^2 := by
  simp only [gram,pairing,← mul_sum]
  congr 1
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [pow_two,sum_mul]
  simp_rw [mul_sum]

lemma Chain.nonneg {Y : List (MatrixAt n)} (h : Chain C w₁ π₁ Y) :
    ∀ A ∈ Y, 0 ≤ ∑ j, ∑ k, A j k := by
  induction π₁ generalizing Y with
  | start =>
    rw [show Y = [] from h]
    simp
  | next _ _ _ _ _ _ ih =>
    obtain ⟨_,_,L,_,rfl,_,_,_,u⟩ := h
    intro A g
    rcases List.mem_cons.mp g with rfl|q
    · rw [sum_gram L]
      positivity
    exact ih u _ q

theorem self_nonneg : 0 ≤ selfRate C π₁ := by
  rw [selfRate]
  split
  next h =>
    obtain ⟨w,y⟩ := h.choose_spec
    rw [fullRate]
    exact mul_nonneg (by norm_num) (sum_nonneg fun x _ =>
      Chain.nonneg C π₁ y _ (List.mem_ofFn.mpr ⟨x,rfl⟩))
  exact le_rfl

#print axioms sum_gram
#print axioms Chain.nonneg
#print axioms self_nonneg
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

