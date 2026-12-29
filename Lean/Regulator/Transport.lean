import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Finite interval estimates in Chapter 2 and the fixed-input limit in Chapter 20.
The nonlinear row identities and the analytic one-step bounds are hypotheses.
-/

open Filter Finset Real
open scoped Topology

namespace YMCS.Transport

/-- A whole interval bound with one payment of the initial constant.
The weights may depend on the last grid. -/
theorem interval {n : ℕ} {Y w : ℕ → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hw : ∀ j < n, 0 ≤ w j)
    (h : ∀ j ≤ n, Y j ≤ C + ∑ k ∈ range j, w k * Y k) :
    Y n ≤ C * exp (∑ k ∈ range n, w k) := by
  let F (j : ℕ) := C + ∑ k ∈ range j, w k * Y k
  have bound : ∀ j ≤ n, F j ≤ C * exp (∑ k ∈ range j, w k) := by
    intro j hj
    induction j with
    | zero => simp [F]
    | succ j ih =>
      have hj' : j < n := hj
      have h0 := hw j hj'
      have h1 := ih hj'.le
      calc
        F (j+1) = F j + w j * Y j := by simp only [F, sum_range_succ]; ring
        _ ≤ C * exp (∑ k ∈ range j, w k) +
            w j * (C * exp (∑ k ∈ range j, w k)) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left ((h j hj'.le).trans h1) h0)
        _ = C * exp (∑ k ∈ range j, w k) * (w j + 1) := by ring
        _ ≤ C * exp (∑ k ∈ range j, w k) * exp (w j) :=
          mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
        _ = _ := by rw [sum_range_succ, exp_add, mul_assoc]
  exact (h n le_rfl).trans (bound n le_rfl)

private theorem geom {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (j : ℕ) :
    ∑ k ∈ range j, a^k ≤ (1-a)⁻¹ := by
  have g := hasSum_geometric_of_lt_one ha ha'
  exact (g.summable.sum_le_tsum (range j) (fun k _ => pow_nonneg ha k)).trans_eq g.tsum_eq

/-- The curvature telescope, indexed by distance to the last grid.
Both geometric series have bounds independent of the length n. -/
theorem curvature {n : ℕ} {Y : ℕ → ℝ} {C A B a q : ℝ}
    (hc : 0 ≤ C) (ha : 0 ≤ a) (ha' : a < 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ j ≤ n, Y j ≤ C + ∑ k ∈ range j, (A*a^k * Y k + B*q^k)) :
    Y n ≤ (C + B*(1-q)⁻¹) * exp (A*(1-a)⁻¹) := by
  have hD : 0 ≤ C + B*(1-q)⁻¹ := by have := sub_pos.mpr hq'; positivity
  apply le_trans (b := (C + B*(1-q)⁻¹) * exp (∑ k ∈ range n, A*a^k))
  · refine interval hD (fun k _ => by positivity) ?_
    intro j hj
    have r := h j hj
    rw [sum_add_distrib, ← mul_sum] at r
    linarith only [r, mul_le_mul_of_nonneg_left (geom hq hq' j) hB]
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (geom ha ha' n) hA)) hD

/-- Each summand includes its weight and the absolute coefficient.
Apply to the outputs for one fixed input, with the norm of that input in C. -/
theorem fixed_input {ι : Type*} {row : ℕ → ι → ℝ} {v : ι → ℝ} {C : ℝ}
    (nn : ∀ i, 0 ≤ v i)
    (lim : ∀ i, Tendsto (fun n => row n i) atTop (𝓝 (v i)))
    (fin : ∀ s : Finset ι, ∀ᶠ n in atTop, ∑ i ∈ s, row n i ≤ C) :
    Summable v ∧ ∑' i, v i ≤ C := by
  have h : ∀ s : Finset ι, ∑ i ∈ s, v i ≤ C := by
    intro s
    exact le_of_tendsto (tendsto_finsetSum s (fun i _ => lim i)) (fin s)
  exact ⟨summable_of_sum_le nn h, Real.tsum_le_of_sum_le nn h⟩

end YMCS.Transport
