import CloverShellCoarseFixed
/-! Choose an integer blocking depth at the same spacing as the signed regulator, with any base above one. -/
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

def gridDepth (b : ℕ) (θ : ℝ) (q : Mesh 1) := Nat.log b (powerStride θ q)

def radixStep (b : ℕ) (θ : ℝ) (q : Mesh 1) := b ^ gridDepth b θ q

lemma radix_le (b : ℕ) (θ : ℝ) (q : Mesh 1) : radixStep b θ q ≤ powerStride θ q :=
  Nat.pow_log_le_self b (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))

lemma radix_lower (g : 1 < b) (θ : ℝ) (q : Mesh 1) :
    powerStride θ q < radixStep b θ q * b := by
  rw [radixStep,← pow_succ]
  exact Nat.lt_pow_succ_log_self g _

lemma radix_pos (g : 1 < b) (θ : ℝ) (q : Mesh 1) : 0 < radixStep b θ q :=
  pow_pos (by omega : 0 < b) _
end Unpaired

end YMCS.Marked.Shell
end
