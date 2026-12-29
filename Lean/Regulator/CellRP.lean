import CellRPSum
import CellRPBound
import CellStrict
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

open Filter Strip
variable (w : Across N r)

theorem natural_rp (p : 0 ≤ β) (a : ℕ) {f : Interior N r → ℂ} {c : ℝ}
    (u : 0 < c) (m : Measurable f) (v : ∀ x, ‖f x‖ ≤ c) :
    0 ≤ ∫ U, density β (a:ℤ) U * f (w.near U) * conj (f (w.far U)) ∂prior N :=
  ge_of_tendsto (gram_limit w p a m v) (Eventually.of_forall fun j => polynomial_rp w p j a u m v)

lemma flip_sign (q : ℤ) (w : q < 0) (U : Field N) :
    density β q U = conj (density β (q.natAbs:ℤ) U) := by
  simp only [density,determinant,if_pos w,if_neg (not_lt.mpr (Int.natCast_nonneg q.natAbs)),
    Int.natAbs_natCast,map_mul,map_pow,Complex.conj_ofReal]
  rfl

theorem Across.positive (p : 0 ≤ β) (k : ℤ) {f : Interior N r → ℂ} {c : ℝ}
    (m : Measurable f) (v : ∀ x, ‖f x‖ ≤ c) :
    0 ≤ ∫ U, density β k U * f (w.near U) * conj (f (w.far U)) ∂prior N := by
  have d : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have t : ∀ x, ‖f x‖ ≤ max c 1 := fun x => (v x).trans (le_max_left _ _)
  by_cases y₀ : k < 0
  · have z := natural_rp w p k.natAbs d (Complex.continuous_conj.measurable.comp m)
      (fun x => by simpa using t x)
    have starpos {v : ℂ} (h : 0 ≤ v) : 0 ≤ conj v := by
      obtain ⟨a,b⟩ := Complex.nonneg_iff.mp h
      rw [Complex.nonneg_iff,Complex.conj_re,Complex.conj_im,← b,neg_zero]
      exact ⟨a,rfl⟩
    have y := starpos z
    rw [← integral_conj] at y
    simpa only [flip_sign k y₀,map_mul,starRingEnd_self_apply,Function.comp_apply] using y
  have g := natural_rp w p k.natAbs d m t
  rwa [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt y₀)] at g

/-- Link reflection about the two cuts normal to the last axis. No
gauge invariance is required of either the links in the half torus
or the bounded complex function of them. -/
theorem link_rp (e : (N 2).val = r+1+r+1) (p : 0 ≤ β) (k : ℤ) {f : Interior N r → ℂ} {c : ℝ}
    (m : Measurable f) (v : ∀ x, ‖f x‖ ≤ c) :
    0 ≤ ∫ U, density β k U * f (early e U) * conj (f (late e U)) ∂prior N :=
  (cuts e).positive p k m v

end Plane

end Bridge

end
end YMCS.Torus
