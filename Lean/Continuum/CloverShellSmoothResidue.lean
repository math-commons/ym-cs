import CloverShellSmoothStride
/-! Bounded length adjustments into any affine progression of positive stride. -/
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

def residueStep (m b : ℕ) (q : Mesh 1) := m - S.len q % m + b

lemma residue_small (m b : ℕ) : smallStep L (residueStep S m b) := by
  have t (n : ℕ) : Tendsto (fun q : Mesh 1 => q.a*(residueStep S m b q:ℝ)^n)
      (approach thermalNode L) (𝓝 0) := by
    have b₀ := (spacing L).mul_const (((m+b:ℕ):ℝ)^n)
    rw [zero_mul] at b₀
    refine squeeze_zero (fun q => mul_nonneg q.pos.le (by positivity)) (fun q => ?_) b₀
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by unfold residueStep; omega : residueStep S m b q ≤ m+b)) n) q.pos.le
  exact ⟨⟨le_rfl,by simpa only [pow_one] using t 1⟩,t 4⟩

def residueArm (m b j : ℕ) := advanceArm S (residue_small S m b).1 (m*j+1)

lemma residue_size (m b j : ℕ) : (residueArm S m b j).size = S.size := by
  simp [residueArm,advanceArm]

theorem residue_count (h : 0 < m) (b j : ℕ) (q : Mesh 1) :
    ∃ t, (residueArm S m b j).len q = b+m*t := by
  let d := residueStep S m b q
  have a : S.len q + d = b + m*(1+S.len q/m) := by
    have := Nat.mod_add_div (S.len q) m
    have := Nat.mod_lt (S.len q) h
    unfold d residueStep
    rw [Nat.mul_add,mul_one]
    omega
  refine ⟨1+S.len q/m+j*d,?_⟩
  change S.len q + (m*j+1)*d = _
  rw [show S.len q+(m*j+1)*d = S.len q+d+m*(j*d) by ring,a]
  ring
end Unpaired

end YMCS.Marked.Shell
end
