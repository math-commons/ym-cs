import SignedFiveBoard
/-! A tail estimate uniform over energy thresholds and measurable complex marks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {w : Mesh 1 → ℕ} {δ v C : ℝ}

lemma Box.grow (h : Box r F) (a : r ≤ m) : Box m F where
  meas := h.meas
  small := h.small
  localize _ _ l := h.localize _ _ fun x d g => l x d (fun j => (g j).trans_le a)

lemma sample_rare (n i : ℕ) (p : 0 < β) (k : ℤ) (h : 0 < i)
    (q : tiltedCube β C (4*(n+1)*i) (Torus.gauge β))
    (t : Real.log β ≤ (i:ℝ)^3) (b : ∀ d, m+1 ≤ (N d).val)
    (a : m ≤ radius n + 1)
    (u : ∀ f : Probe, (∀ d, block (radius n) d f) →
      readout β k N f ^ ((2*i)^3) ≤
        readout β k (board (radius n) i) (fill (radius n) i f) * Real.exp 1 ^ ((2*i)^3))
    (g : Box (radius n) F) (s : Rare m v F) :
    ‖expectation β k F‖ ≤ 4 * Real.exp (overhead k n C - β*v/16+1) := by
  have e := read_parts g N β k
  rw [pull_self] at e
  rw [e,← weight_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (remove_power h (u _ (mask_local g j))
    (cost_terminal p.le k h q t a (mask_spends b g s j i))) (norm_nonneg _)

lemma full_cost (k : ℤ) (n : ℕ) (C x : ℝ) :
    4 * Real.exp (overhead k n C - x + 1) ≤
    Real.exp ((512*tariff k+8*C+6)*((n:ℝ)+1)^3 - x) := by
  have b : (4:ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,overhead]
  have u := congrArg (Nat.cast : ℕ → ℝ) (exact_width n)
  unfold Unpaired.width at u
  push_cast at u
  rw [u]
  have d : 1 ≤ ((n:ℝ)+1)^3 := one_le_pow₀ (by simp)
  linarith only [d]

end YMCS.Marked.Shell.LocalPhase
end
