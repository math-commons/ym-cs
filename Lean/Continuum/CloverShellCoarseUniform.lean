import CloverShellCoarseDescent
/-! Uniform recovery for mesh-dependent strides, initial offsets and evaluation positions. -/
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

def NearStride (M J : ι → ℕ) := ∃ n, ∀ q, J q ≤ n*M q

def FlatScale (F : Filter ι) (M : ι → ℕ) (h : ℕ) (H : ι → ℕ → ℂ) :=
  ∀ J, NearStride M J → Tendsto (fun q => scaledDiff (M q) h (H q) (J q)) F (𝓝 0)

theorem recover_scale (p : ∀ q, 0 < M q) (r : ∀ q, R q ≤ M q)
    (a : FlatScale F M (h+1) H) (u : NearStride M J) :
    Tendsto (fun q => scaledDiff (M q) h (H q) (J q) - variation (M q) (H q) h (R q)) F (𝓝 0) := by
  obtain ⟨n,y⟩ := u
  choose peak w z using fun q =>
    peak_index (fun t => ‖scaledDiff (M q) (h+1) (H q) t‖) ((n+1+h)*M q)
  have b := (a peak ⟨n+1+h,w⟩).norm.const_mul (2*((n+1+h:ℕ):ℝ))
  rw [norm_zero,mul_zero] at b
  exact squeeze_zero_norm (fun q => interval_recovery (p q) (norm_nonneg _) (y q) (r q) (z q)) b
end Unpaired

end YMCS.Marked.Shell
end
