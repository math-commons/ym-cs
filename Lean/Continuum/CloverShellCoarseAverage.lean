import CloverShellSmoothCommon
import CloverShellSmoothStrideSpots
/-! A stride difference of order h is a positive average of scaled unit differences of order h. -/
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
variable {h : ℕ} {U : ℕ → ℂ} {z : ℂ}

lemma stride_telescope (U : ℕ → ℂ) (m s h : ℕ) :
    variation m U (h+1) s =
      ∑ i ∈ range m, variation m (diff 1 U) h (s+i) := by
  have a (j : ℕ) : variation m (diff 1 U) h j =
      variation m U h j - variation m U h (j+1) := by
    unfold diff
    rw [variation_sub m h j U (fun t => U (t+1)),← variation_offset]
  rw [variation]
  simp only [a,Nat.add_assoc]
  simpa only [Nat.add_zero,Nat.add_assoc] using
    (sum_range_sub' (fun i => variation m U h (s+i)) m).symm

theorem stride_average (p : 0 < m)
    (u : ∀ t ≤ h*m, ‖(m:ℂ)^h * variation 1 U h (s+t) - z‖ ≤ B) :
    ‖variation m U h s - z‖ ≤ B := by
  induction h generalizing U s with
  | zero => simpa [variation] using u 0 (by omega)
  | succ h ih =>
    have a (i : ℕ) (v : i < m) :
        ‖(m:ℂ) * variation m (diff 1 U) h (s+i) - z‖ ≤ B := by
      rw [← variation_mul]
      apply ih
      intro t y
      rw [variation_mul,← variation_step,← mul_assoc,← pow_succ,Nat.add_assoc]
      exact u _ (by rw [Nat.succ_mul]; omega)
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (m:ℝ))
    rw [stride_telescope,← Complex.norm_natCast,← norm_mul,mul_sub,mul_sum,
      show (m:ℂ)*z = ∑ _i ∈ range m, z by simp,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i w => a i (mem_range.mp w))).trans_eq ?_)
    simp
end Unpaired

end YMCS.Marked.Shell
end
