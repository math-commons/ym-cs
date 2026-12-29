import CloverShellCoarseInterpolate
/-! The growing stride is controlled in physical units at the actual scaling dimension of the observable. -/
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

structure SparseScale (L : Period) (M : Mesh 1 → ℕ) (n h : ℕ) : Prop where
  pos : ∀ q, 0 < M q
  small : Reaches L M 0
  rate : Tendsto (fun q : Mesh 1 => (q.a*M q)^h / q.a^n) (approach thermalNode L) (𝓝 0)

lemma SparseScale.near (v : SparseScale L M n h) (y : NearStride M J) : Reaches L J 0 := by
  obtain ⟨k,t⟩ := y
  have b := v.small.2.const_mul (k:ℝ)
  rw [mul_zero] at b
  refine ⟨le_rfl,squeeze_zero (fun q => mul_nonneg q.pos.le (by positivity)) (fun q => ?_) b⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast t q) q.pos.le

lemma near_zero (M : ι → ℕ) : NearStride M (fun _ => 0) := ⟨0,by simp⟩

lemma near_progression (a : ∀ q, R q ≤ M q) (j : ℕ) :
    NearStride M (fun q => R q+j*M q) := by
  refine ⟨j+1,fun q => ?_⟩
  dsimp only
  rw [Nat.succ_mul]
  have := a q
  omega

def toMultiple (m s : ℕ) := m - s % m

lemma toMultiple_le (m s : ℕ) : toMultiple m s ≤ m := Nat.sub_le _ _

lemma toMultiple_dvd (e : 0 < m) (s j : ℕ) :
    m ∣ s + (toMultiple m s+j*m) := by
  have a := Nat.mod_add_div s m
  have c := Nat.mod_lt s e
  refine ⟨1+s/m+j,?_⟩
  rw [Nat.mul_add,Nat.mul_add,mul_one,mul_comm j]
  unfold toMultiple
  omega
end Unpaired

end YMCS.Marked.Shell
end
