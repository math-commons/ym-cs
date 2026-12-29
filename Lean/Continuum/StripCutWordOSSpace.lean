import StripCutWordOSKernel
/-! The pre-Hilbert space of finite sums, its separated completion, and the kernel vectors. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}

abbrev Pre (A : Law) := Point A →₀ ℂ

instance core : PreInnerProductSpace.Core ℂ (Pre A) where
  inner f g := f.sum fun x z => g.sum fun y w => star z * w * kernel x y
  conj_inner_symm f g := by
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum]
    congr! 6
    rename_i x z y w
    have h : conj (kernel y x) = kernel x y := kernel_star x y
    simp [h,mul_comm]
  add_left _ _ _ := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left _ _ _ := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]
  re_inner_nonneg f := (Complex.nonneg_iff.mp (kernel_nonneg f.support f)).1

instance preGroup : SeminormedAddCommGroup (Pre A) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance preSpace : InnerProductSpace ℂ (Pre A) := .ofCore _

abbrev Space (A : Law) := UniformSpace.Completion (Pre A)

def ket (x : Point A) : Pre A := Finsupp.single x 1

lemma inner_pre (f g : Pre A) :
    ⟪f,g⟫_ℂ = f.sum fun x z => g.sum fun y w => star z * w * kernel x y := rfl

lemma inner_single (x y : Point A) (a b : ℂ) :
    ⟪Finsupp.single x a,Finsupp.single y b⟫_ℂ = star a * b * kernel x y := by
  rw [inner_pre]
  simp

lemma inner_ket (x y : Point A) : ⟪ket x,ket y⟫_ℂ = kernel x y := by
  simp [ket,inner_single]

def state (x : Point A) : Space A := ↑(ket x)

theorem correlation (x y : Point A) :
    ⟪state x,state y⟫_ℂ = A.data (x.time+y.time) x.label y.label := by
  rw [state,state,UniformSpace.Completion.inner_coe,inner_ket]
  rfl

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
