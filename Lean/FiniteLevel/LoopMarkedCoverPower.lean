import LoopMarkedCoverAvoid
/-!
# A physical separation gives at most inverse-square loss near contact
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

def saving (α : ℝ) := if 1 ≤ α then α else 2*Real.log α

lemma two_log {x : ℝ} (h : 0 < x) : 2*Real.log x ≤ x := by
  have z := Real.log_le_sub_one_of_pos (div_pos h zero_lt_two)
  rw [Real.log_div h.ne' (by norm_num)] at z
  linarith only [z,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma half_log (p : 2 ≤ l.val) : 1 ≤ 2*Real.log l.val := by
  have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at z
  have t := Real.log_le_log zero_lt_two (show (2:ℝ) ≤ l.val by exact_mod_cast p)
  linarith

lemma power_save (p : 2 ≤ l.val) {α : ℝ} (h : 0 < α) (u : ℕ) :
    saving α + u ≤ (l.val:ℝ)^u * α := by
  rw [saving]
  split
  next z =>
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ,mul_right_comm,Nat.cast_succ]
      have x := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ l.val by exact_mod_cast p)
        (mul_pos (pow_pos (by positivity : (0:ℝ) < l.val) u) h).le
      linarith only [x,ih,z,Nat.cast_nonneg (α:=ℝ) u]
  have u₀ := mul_le_mul_of_nonneg_left (half_log p) (Nat.cast_nonneg (α:=ℝ) u)
  have t := two_log (mul_pos (pow_pos (by positivity : (0:ℝ) < l.val) u) h)
  rw [Real.log_mul (by positivity) h.ne',Real.log_pow] at t
  linarith only [u₀,t]

#print axioms two_log
#print axioms half_log
#print axioms power_save
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

