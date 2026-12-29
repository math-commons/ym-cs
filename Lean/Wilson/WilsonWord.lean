import WilsonContact
/-!
# Operator norm and quadratic trace cancellation for an ordered Wilson product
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



open scoped Matrix.Norms.L2Operator
open Matrix (single)
lemma entry_op (A : Block) (x : ℝ) (h : ∀ i j, ‖A i j‖ ≤ x) : ‖A‖ ≤ 4*x := by
  have rep : (∑ i : Color, ∑ j : Color, A i j • (Matrix.single i j (1:ℂ))) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply,Matrix.single_apply]
  have bound (i j : Color) : ‖A i j • Matrix.single i j (1:ℂ)‖ ≤ x := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Ink.basis_norm i j)).trans (h i j)
  rw [← rep]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _i : Color, ∑ _j : Color, x) ?_ ?_)
  · exact sum_le_sum (fun i _ => (norm_sum_le _ _).trans
      (sum_le_sum (fun j _ => bound i j)))
  simp [Color]
  linarith

lemma telescoped (D : Fin n → Block) (x : ℝ) (h : ∀ j, ‖D j‖ ≤ 1)
    (b : ∀ j, ‖D j-1‖ ≤ x) : ‖(List.ofFn D).prod - 1‖ ≤ n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    let B := fun j : Fin n => D j.succ
    have r : D 0 * (List.ofFn B).prod - 1 =
        D 0 * ((List.ofFn B).prod - 1) + (D 0 - 1) := by rw [mul_sub,mul_one]; abel
    rw [List.ofFn_succ,List.prod_cons,r]
    refine (norm_add_le _ _).trans ?_
    have q := (norm_mul_le (D 0) ((List.ofFn B).prod-1)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h 0))
    exact (add_le_add (q.trans (ih B (fun j => h _) (fun j => b _))) (b 0)).trans_eq
      (by push_cast; ring)

lemma quadratic_trace (P : Contour N) (Y : Field N) :
    ‖P.value Y - 1‖ = ‖(P.hol Y).val - 1‖^2 / 2 := by
  have s := Complex.conj_eq_iff_re.mp (P.real Y)
  have b := (Complex.re_le_norm _).trans (P.bound Y)
  rw [← s,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr b),P.half,wilson_norm]
  ring

#print axioms entry_op
#print axioms telescoped
#print axioms quadratic_trace
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
