import CloverShellSmoothMean
/-! Control the empty partition factor with exactly the same normalization as the marks. -/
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
variable {w l h : ℕ} {ρ X Y : ℝ}

lemma empty_average (g : 0 ≤ β) (k : ℤ) (N : Shape) :
    expectation β k (sample N .empty) = 1 := by
  have v : Z N β k ≠ 0 := by
    intro e
    have a := (strict_trace N g k).2
    rw [e,Complex.zero_re] at a
    exact lt_irrefl _ a
  simp only [sample,Torus.Bridge.Strip.Mask.empty,Complex.ofReal_one,expectation,mul_one]
  exact div_self v

lemma high_empty (g : 0 ≤ β) (t : 0 < i) (l m b d : ℕ) (e : 1+(2*i+2*i*h) ≤ s) :
    ((2*i:ℕ):ℝ)^h * ‖variation d (pay β l m b (2*i)) h s‖ ≤ 2*(d:ℝ)^h := by
  have z : expand 0 2 i .empty = .empty := by
    apply same
    intro U
    simp [expand,Torus.Bridge.Strip.Mask.empty]
  have v (s : ℕ) : weightedRead β l m b (2*i) .empty s = pay β l m b (2*i) s := by
    rw [weightedRead,empty_average g,one_mul]
    rfl
  rw [← funext v]
  refine signed_high g l m b d t (show block 0 2 .empty from fun _ _ _ => rfl) e (by norm_num) ?_
  have a (N : Shape) : readout β l N .empty = 1 := by
    change ‖expectation β l (sample N .empty)‖ = 1
    rw [empty_average g,norm_one]
  rw [z,a,show span 0 i = 2*i by simp [span],self_penalty _ _ _ _ (by omega),
    Real.exp_zero,one_mul]
  exact one_lt_pow₀ (by norm_num) (by omega)

end Unpaired

end YMCS.Marked.Shell
end
