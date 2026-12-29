import CloverShellCoarseInterpolate
/-! Unit-weight rectangular averaging of a signed sequence, commuting with the coarse finite difference. -/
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

def blockAvg (m : ℕ) (U : ℕ → ℂ) (j : ℕ) :=
  (∑ i ∈ range m, U (i+j*m)) / (m:ℂ)

lemma avg_difference (m : ℕ) (U : ℕ → ℂ) (h j : ℕ) :
    variation 1 (blockAvg m U) h j =
      (∑ i ∈ range m, variation m U h (i+j*m)) / (m:ℂ) := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    rw [variation,ih,ih,← sub_div,← sum_sub_distrib]
    simp only [variation,Nat.succ_mul,Nat.add_assoc]

lemma avg_uniform (p : 0 < m) (t : ∀ i < m, ‖z-U i‖ ≤ B) :
    ‖z - (∑ i ∈ range m, U i) / (m:ℂ)‖ ≤ B := by
  have w : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  rw [← mul_div_cancel_left₀ z w,← sub_div,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity),show (m:ℂ)*z = ∑ _i ∈ range m, z by simp,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i a => t i (mem_range.mp a))).trans_eq ?_)
  simp [mul_comm]

theorem interval_avg (p : 0 < m) (a : 0 ≤ B) (y : j ≤ n*m)
    (v : ∀ t ≤ (n+1+h)*m, ‖scaledDiff m (h+1) U t‖ ≤ B) :
    ‖scaledDiff m h U j - variation 1 (blockAvg m U) h 0‖ ≤ 2*((n+1+h:ℕ):ℝ)*B := by
  simp only [avg_difference,zero_mul,add_zero]
  exact avg_uniform (U:=variation m U h) p (fun _ w => interval_recovery p a y w.le v)
end Unpaired

end YMCS.Marked.Shell
end
