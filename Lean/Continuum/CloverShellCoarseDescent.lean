import CloverShellCoarseSwing
/-! Recover a lower scaled derivative anywhere within a bounded multiple of the stride, from equally spaced samples. -/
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

theorem interval_recovery (p : 0 < m) (a : 0 ≤ B) (y : j ≤ n*m) (l : s ≤ m)
    (v : ∀ t ≤ (n+1+h)*m, ‖scaledDiff m (h+1) U t‖ ≤ B) :
    ‖scaledDiff m h U j - variation m U h s‖ ≤ 2*((n+1+h:ℕ):ℝ)*B := by
  have e (t : ℕ) (u : t ≤ (n+1+h)*m) := interval_swing p a u v
  rw [norm_sub_rev]
  apply stride_average p
  intro t w
  have c : (n+1+h)*m = n*m+m+h*m := by ring
  have x := e j (by omega)
  have b := e (s+t) (by omega)
  change ‖scaledDiff m h U (s+t) - scaledDiff m h U j‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (scaledDiff m h U 0) _).trans ?_
  rw [norm_sub_rev _ (scaledDiff m h U 0),mul_assoc,two_mul]
  exact add_le_add b x
end Unpaired

end YMCS.Marked.Shell
end
