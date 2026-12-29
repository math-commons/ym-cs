import CloverShellCoarseAverage
/-! A bound for the variation of the scaled derivative on a whole interval from the next scaled order. -/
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

def scaledDiff (m h : ℕ) (U : ℕ → ℂ) (s : ℕ) :=
  (m:ℂ)^h * variation 1 U h s

lemma scaled_step (m h : ℕ) (U : ℕ → ℂ) (s : ℕ) :
    (m:ℂ) * (scaledDiff m h U s - scaledDiff m h U (s+1)) =
      scaledDiff m (h+1) U s := by
  simp only [scaledDiff,variation,pow_succ']
  ring

theorem interval_swing (p : 0 < m) (a : 0 ≤ B) (y : j ≤ n*m)
    (v : ∀ t ≤ n*m, ‖scaledDiff m (h+1) U t‖ ≤ B) :
    ‖scaledDiff m h U 0 - scaledDiff m h U j‖ ≤ n*B := by
  have eq : scaledDiff m h U 0 - scaledDiff m h U j =
      ∑ i ∈ range j, (scaledDiff m h U i - scaledDiff m h U (i+1)) :=
    (sum_range_sub' (scaledDiff m h U) j).symm
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (m:ℝ))
  rw [eq,← Complex.norm_natCast,← norm_mul,mul_sum,Complex.norm_natCast]
  simp only [scaled_step]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i w => v i
    ((mem_range.mp w).le.trans y)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,mul_comm (m:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast y) a

lemma peak_index (f : ℕ → ℝ) (j : ℕ) : ∃ i ≤ j, ∀ t ≤ j, f t ≤ f i := by
  obtain ⟨i,w,v⟩ := exists_max_image (range (j+1)) f ⟨0,by simp⟩
  exact ⟨i,by simpa using w,fun t a => v t (by simpa using a)⟩
end Unpaired

end YMCS.Marked.Shell
end
