import CloverShellCoarseScale
/-! From physical high differences to an interpolation bound uniform along a growing interval. -/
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
variable {M J R : Mesh 1 → ℕ} {h l : ℕ} {z : ℂ}

theorem flat_of_scaled (v : SparseScale L M n h) {H : Mesh 1 → ℕ → ℂ}
    (u : ∀ J, NearStride M J → ∃ C : ℝ, ∀ᶠ q in approach thermalNode L,
      ‖variation 1 (H q) h (J q)‖ ≤ C*(q.a*↑(1:ℕ))^h / q.a^n) :
    FlatScale (approach thermalNode L) M h H := by
  intro J y
  obtain ⟨C,b⟩ := u J y
  have t := v.rate.const_mul C
  rw [mul_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [b] with q w
  rw [scaledDiff,norm_mul,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (M q:ℝ)^h)).trans_eq ?_
  rw [Nat.cast_one,mul_one,mul_pow]
  ring

def enlarge (S : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L)) (p : Reaches L J 0) :=
  advanceArm S p 1

lemma enlarge_len (S : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L)) (p : Reaches L J 0)
    (q : Mesh 1) : (enlarge S p).len q = S.len q + J q := by simp [enlarge,advanceArm]
end Unpaired

end YMCS.Marked.Shell
end
