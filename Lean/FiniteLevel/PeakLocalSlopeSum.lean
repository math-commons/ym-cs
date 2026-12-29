import PeakLocalSparse
/-!
# A diagonal square bound summed over the endpoint masses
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

def toll (ρ : Site M → ℝ) (R : ℝ) (N : ℕ) (x : Site M) :=
  (N:ℝ)⁻¹ ^ 2 * ∑ k ∈ range N, if ρ x ≤ 3*geo R k then (geo R k)⁻¹ ^ 2 else 0

lemma toll_le (hh : 0 < h) (hr : h ≤ R) (e : |ρ y-ρ x| ≤ h) (N : ℕ) :
    (h⁻¹*(shade ρ R N y - shade ρ R N x))^2 ≤ toll ρ R N x := by
  have eq : h⁻¹*(shade ρ R N y - shade ρ R N x) =
      (N:ℝ)⁻¹ * ∑ k ∈ range N, slope h (geo R k) (ρ y) (ρ x) := by
    simp only [shade,slope,← mul_sum,sum_sub_distrib]
    ring
  rw [eq,mul_pow,sparse_sq hh hr e,toll]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (sq_nonneg _)
  exact slope_sq hh (hr.trans (geo_le (hh.trans_le hr) k)) e

theorem toll_sum (ρ : Site M → ℝ) (R : ℝ) (N : ℕ) (v : Uniform M) :
    ∑ x, toll ρ R N x * ‖v x‖^2 =
      (N:ℝ)⁻¹ ^ 2 * ∑ k ∈ range N, (geo R k)⁻¹ ^ 2 * mass ρ (3*geo R k) v := by
  unfold toll mass zone
  simp only [mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

#print axioms toll_le
#print axioms toll_sum

end YMCS.Peak.Lattice
