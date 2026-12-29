import CloverShellSmoothRestore
/-! Restore one factor of two in an integer side restriction without changing the physical period or the reference count. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {D₀ : ℝ} {jump : Mesh 1 → ℕ}

def offsetStep (m : ℕ) (q : Mesh 1) := if m*2 ∣ S.len q then 0 else m

lemma offset_small (m : ℕ) : smallStep L (offsetStep S m) := by
  have t (n : ℕ) : Tendsto (fun q : Mesh 1 => q.a*(offsetStep S m q:ℝ)^n)
      (approach thermalNode L) (𝓝 0) := by
    have b := (spacing L).mul_const ((m:ℝ)^n)
    rw [zero_mul] at b
    refine squeeze_zero (fun q => mul_nonneg q.pos.le (by positivity)) (fun q => ?_) b
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by unfold offsetStep; split <;> omega : offsetStep S m q ≤ m)) n) q.pos.le
  exact ⟨⟨le_rfl,by simpa only [pow_one] using t 1⟩,t 4⟩

def liftArm (m j : ℕ) := advanceArm S (offset_small S m).1 (2*j+1)

lemma lift_size (m j : ℕ) : (liftArm S m j).size = S.size := by
  simp [liftArm,advanceArm]

lemma lift_divides (m j : ℕ) (u : ∀ q, m ∣ S.len q) (q : Mesh 1) :
    m*2 ∣ (liftArm S m j).len q := by
  change m*2 ∣ S.len q + (2*j+1)*offsetStep S m q
  unfold offsetStep
  split
  · rename_i e
    simpa using e
  rename_i e
  obtain ⟨r,w⟩ := u q
  have a : ¬2 ∣ r := fun v => e (by rw [w]; exact Nat.mul_dvd_mul_left m v)
  rw [w,show m*r+(2*j+1)*m = m*(r+(2*j+1)) by ring]
  exact Nat.mul_dvd_mul_left m (by omega)

end Unpaired

end YMCS.Marked.Shell
end
