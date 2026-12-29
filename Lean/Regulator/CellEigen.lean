import CellRayleigh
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

open YMCS.StripPrice.Cut

variable [DecidableEq I] {T : WilsonSlice.Mat I} (U : Matrix I J ℂ) (b : J)

omit [Fintype J] in
theorem witness (F : Frame T) {c : ℝ} (p : 0 < c) (u : ((Uᴴ * U) b b).re ≤ 1)
    (a : c ≤ ((Uᴴ * T * U) b b).re) : ∃ i, c ≤ F.e i := by
  obtain ⟨w,d,x,y⟩ := rayleigh_split U b F
  rw [x,Complex.ofReal_re] at u
  rw [y,Complex.ofReal_re] at a
  obtain ⟨i,h⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have g (i : I) : w i = 0 := le_antisymm (h i) (d i)
    simp only [g,zero_mul,sum_const_zero] at a
    exact p.not_ge a
  by_contra! e
  have z : ∑ i, w i * F.e i < ∑ i, w i * c := by
    refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (e j).le (d j)) ?_
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (e i) h⟩
  rw [← sum_mul] at z
  exact a.not_gt (z.trans_le (mul_le_of_le_one_left p.le u))

omit [Fintype J] in
theorem trace_floor (h : T.PosSemidef) {c : ℝ} (p : 0 < c) (u : ((Uᴴ * U) b b).re ≤ 1)
    (a : c ≤ ((Uᴴ * T * U) b b).re) (n : ℕ) :
    ∃ z : ℝ, trace (T^n) = ↑z ∧ c^n ≤ z := by
  obtain ⟨i,d⟩ := witness U b (frame h) p u a
  refine ⟨_,(frame h).trace n,(pow_le_pow_left₀ p.le d n).trans ?_⟩
  exact single_le_sum (fun j _ => pow_nonneg ((frame h).nn j) n) (mem_univ i)

end Bridge

end
end YMCS.Torus
