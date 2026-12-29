import LoopMarkedCoverSignal
/-!
# Removing the rate for a quantitative lower bound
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

variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    (h : Panel.path C e w₁ π₁ V T K₁ X)
variable {R : Fin i → MatrixAt n} (y : Exact C π₁ e w₁ X R)
    (u : 0 < i) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (small : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (f : Panel.history C π₁ e w₁ V T K₁ X)

lemma by_rows (A : MatrixAt n) :
    total C.rule w A =
    ∑ j, ∑ k, if j = k ∨ (w j k).claimed then A j k else 0 := by
  rw [total,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  conv_lhs => lhs; rw [show A j j = ∑ k, if j = k then A j k else 0 by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  split_ifs <;> first | rfl | tauto | simp

lemma per_step {L : ℝ} (A : MatrixAt n) (u : ∀ i, ∑ j, |A i j| ≤ L) :
    |total C.rule w A| ≤ n*L := by
  rw [by_rows C w]
  apply (abs_sum_le_sum_abs _ _).trans
  have x (i : Fin n) : |∑ k, if i = k ∨ (w i k).claimed then A i k else 0| ≤ L := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (s:=univ) (f:=fun k => |if i = k ∨ (w i k).claimed then A i k else 0|)
      (g:=fun k => |A i k|) (fun k _ => by split <;> simp)).trans (u i)
  simpa using (sum_le_sum (s:=univ) (fun i _ => x i))

include y in
theorem rate_bound :
    |PairSum.rate C.rule R w| ≤ 3/2 * (i * (n * rowFee s δ β₀ w₁)) := by
  rw [PairSum.rate,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=univ) (fun u _ =>
    per_step C w _ (y.rows C π₁ e u).2)

#print axioms by_rows
#print axioms per_step
#print axioms rate_bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

