import CloverShellLayoutInterval
/-! A Lipschitz estimate in the longitudinal count for each real clover ramp at the actual level. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

variable {a : ℕ}

def RampCap (β : ℝ) (k : ℤ) (N : Shape) (C : ℝ) :=
  ∀ (p : Label) (σ : ℝ), |σ| ≤ 1 → ∀ j : ℕ,
    readout β k N (band β p σ j) ≤ Real.exp (C-j/32)

def drag (B C : ℝ) (j : ℕ) := Real.exp (B-j/32) + Real.exp (C-j/32)

theorem ramp_change (g : 0 < β) (h : 0 < i) (q : 8+2*(2*i) ≤ s)
    (y : stripCap β k i a b B) (l : RampCap β k (dim s a b) C)
    (z : -penalty β k (2*i) (s+d) a b ≤ D)
    (p : Label) (σ : ℝ) (v : |σ| ≤ 1) (j : ℕ) :
    ((2*i:ℕ):ℝ) * ‖expectation β k (sample (dim s a b) (band β p σ j)) -
      expectation β k (sample (dim (s+d) a b) (band β p σ j))‖ ≤
      (Real.exp D*d) * drag B C j := by
  have t := signed_time g.le k a b d h (band_block β p σ j 2) q
    (Real.exp_pos _).le (y p σ v j)
  refine ((le_div_iff₀ (Real.exp_pos _)).mpr t).trans ?_
  rw [div_eq_mul_inv,← Real.exp_neg,mul_comm _ (Real.exp _),mul_comm _ (d:ℝ),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr z) (by positivity))
    (add_le_add le_rfl (l p σ v j)) (add_nonneg (Real.exp_pos _).le (readout_nn _ _ _ _))
    (by positivity)

lemma drag_sum (B C : ℝ) (m : ℕ) :
    ∑ j ∈ range m, 2 * drag B C j ≤ amplitude B + amplitude C := by
  simp only [drag,mul_add,sum_add_distrib]
  simpa only [Nat.zero_add,pow_zero,mul_one] using
    add_le_add (tail_series B 0 m) (tail_series C 0 m)

end Unpaired

end YMCS.Marked.Shell
end
