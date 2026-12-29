import CloverShellCoarseAverageStep
/-! Convergence of signed averages over adjacent blocks suffices to recover every nearby individual value. -/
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

theorem recover_avg (p : ∀ q, 0 < M q)
    (a : FlatScale F M (h+1) H) (u : NearStride M J) :
    Tendsto (fun q => scaledDiff (M q) h (H q) (J q) - variation 1 (blockAvg (M q) (H q)) h 0) F (𝓝 0) := by
  obtain ⟨n,y⟩ := u
  choose peak w z using fun q =>
    peak_index (fun t => ‖scaledDiff (M q) (h+1) (H q) t‖) ((n+1+h)*M q)
  have b := (a peak ⟨n+1+h,w⟩).norm.const_mul (2*((n+1+h:ℕ):ℝ))
  rw [norm_zero,mul_zero] at b
  exact squeeze_zero_norm (fun q => interval_avg (p q) (norm_nonneg _) (y q) (z q)) b

theorem average_recovery (p : ∀ q, 0 < M q) (a : FlatScale F M (h+1) H)
    (v : ∀ j : ℕ, Tendsto (fun q => blockAvg (M q) (H q) j) F (𝓝 z))
    (y : NearStride M J) : Tendsto (fun q => H q (J q)) F (𝓝 z) := by
  have u := fun k => variation_limit (a:=fun q => blockAvg (M q) (H q)) (f:=fun _ => z) 1 k 0 v
  induction h with
  | zero =>
    have b := (recover_avg p a y).add (u 0)
    simpa [scaledDiff,variation] using b
  | succ h ih =>
    apply ih
    intro X x
    have b := (recover_avg p a x).add (u (h+1))
    simpa only [sub_add_cancel,variation_const,add_zero] using b

theorem average_of_near (p : ∀ q, 0 < M q)
    (v : ∀ J, NearStride M J → Tendsto (fun q => H q (J q)) F (𝓝 z)) (j : ℕ) :
    Tendsto (fun q => blockAvg (M q) (H q) j) F (𝓝 z) := by
  choose peak w u using fun q => peak_index (fun t => ‖z-H q (t+j*M q)‖) (M q)
  have a := (tendsto_const_nhds (x:=z)).sub (v (fun q => peak q+j*M q)
    ⟨j+1,fun q => by dsimp only; rw [Nat.succ_mul]; have := w q; omega⟩)
  rw [sub_self] at a
  have b : Tendsto (fun q => z-blockAvg (M q) (H q) j) F (𝓝 0) :=
    squeeze_zero_norm (fun q => avg_uniform (U:=fun t => H q (t+j*M q)) (p q)
      (fun i t => u q i t.le)) (by simpa only [norm_zero] using a.norm)
  have c := (tendsto_const_nhds (x:=z)).sub b
  simpa only [sub_zero,sub_sub_cancel] using c
end Unpaired

end YMCS.Marked.Shell
end
