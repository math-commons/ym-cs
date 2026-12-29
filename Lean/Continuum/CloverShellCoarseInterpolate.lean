import CloverShellCoarseUniform
/-! High order convergence on a sparse arithmetic progression implies convergence at all nearby sites. -/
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
variable {h : ℕ} {H : ι → ℕ → ℂ} {z : ℂ} {M J R : ι → ℕ}

theorem sparse_differences (v : ∀ j : ℕ, Tendsto (fun q => H q (R q+j*M q)) F (𝓝 z)) (h : ℕ) :
    Tendsto (fun q => variation (M q) (H q) h (R q)) F (𝓝 (variation 1 (fun _ => z) h 0)) := by
  have t := variation_limit (a:=fun q j => H q (R q+j*M q)) 1 h 0 v
  simpa only [progression,zero_mul,add_zero] using t

theorem sparse_recovery (p : ∀ q, 0 < M q) (r : ∀ q, R q ≤ M q)
    (a : FlatScale F M (h+1) H)
    (v : ∀ j : ℕ, Tendsto (fun q => H q (R q+j*M q)) F (𝓝 z))
    (y : NearStride M J) : Tendsto (fun q => H q (J q)) F (𝓝 z) := by
  induction h with
  | zero =>
    have m := (recover_scale p r a y).add (sparse_differences v 0)
    simpa [scaledDiff,variation] using m
  | succ h ih =>
    apply ih
    intro X x
    have m := (recover_scale p r a x).add (sparse_differences v (h+1))
    simpa only [sub_add_cancel,variation_const,add_zero] using m
end Unpaired

end YMCS.Marked.Shell
end
