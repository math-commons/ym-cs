import PeakLocalShade
/-!
# Only one ramp can vary across a single edge
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}

def slope (h R s t : ℝ) := h⁻¹ * (ramp R s - ramp R t)

lemma slope_ne (hr : 0 < R) (e : |s-t| ≤ h) (a : slope h R s t ≠ 0) :
    R-h < t ∧ t < 2*R+h := by
  refine ramp_change hr e ?_
  intro z
  exact a (by rw [slope,z,mul_zero])

lemma slope_gap (hh : 0 < h) (hr : h ≤ R) (e : |s-t| ≤ h) (lt : k < u)
    (a : slope h (geo R k) s t ≠ 0) : slope h (geo R u) s t = 0 := by
  have hp := hh.trans_le hr
  by_contra b
  have p := (slope_ne (geo_pos hp k) e a).2
  have q₀ := (slope_ne (geo_pos hp u) e b).1
  linarith only [p,q₀,geo_gap hp lt,geo_le hp k,hr]

theorem sparse_sq (hh : 0 < h) (hr : h ≤ R) (e : |s-t| ≤ h) (N : ℕ) :
    (∑ k ∈ range N, slope h (geo R k) s t)^2 =
      ∑ k ∈ range N, (slope h (geo R k) s t)^2 := by
  rw [sq,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_sum,sum_eq_single_of_mem k hk,← sq]
  intro u _ ne
  rcases lt_or_gt_of_ne ne with a | a
  · by_cases z : slope h (geo R u) s t = 0
    · rw [z,mul_zero]
    rw [slope_gap hh hr e a z,zero_mul]
  by_cases z : slope h (geo R k) s t = 0
  · rw [z,zero_mul]
  rw [slope_gap hh hr e a z,mul_zero]

theorem slope_sq (hh : 0 < h) (hr : h ≤ R) (e : |s-t| ≤ h) :
    (slope h R s t)^2 ≤ if t ≤ 3*R then R⁻¹ ^ 2 else 0 := by
  have hp := hh.trans_le hr
  split
  · rw [← sq_abs (slope _ _ _ _)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [slope,abs_mul,abs_of_pos (inv_pos.mpr hh)]
    exact (mul_le_mul_of_nonneg_left (ramp_lip hp e)
      (inv_nonneg.mpr hh.le)).trans_eq (by field_simp)
  rename_i a
  have z : slope h R s t = 0 := by
    by_contra b
    linarith only [a,(slope_ne hp e b).2,hr]
  simp [z]

#print axioms sparse_sq
#print axioms slope_sq

end YMCS.Peak.Lattice
