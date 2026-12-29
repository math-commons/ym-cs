import PeakLocalSlopeSum
/-!
# Quadratic growth costs at most an inverse number of annuli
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

def Quad (ρ : Site M → ℝ) (h R L c : ℝ) (F : Axis → Uniform M) :=
  ∀ i s, R ≤ s → s ≤ L → h^3 * mass ρ s (F i) ≤ c*s^2

lemma Quad.toll (g : Quad ρ h R (3*geo R N) c F) (hr : 0 < R)
    (hn : 0 < N) (j : Axis) :
    h^3 * (∑ x, Lattice.toll ρ R N x * ‖F j x‖^2) ≤ 9*c/N := by
  rw [toll_sum,mul_left_comm,mul_sum]
  have e (k : ℕ) (hk : k ∈ range N) :
      h^3*((geo R k)⁻¹ ^ 2 * mass ρ (3*geo R k) (F j)) ≤ 9*c := by
    have hp := geo_pos hr k
    have z := g j (3*geo R k) (by linarith only [geo_le hr k,hp])
      (mul_le_mul_of_nonneg_left (geo_mono hr (mem_range.mp hk).le) (by norm_num))
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans_eq (by field_simp; ring)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum e) (sq_nonneg _)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem Quad.edge (g : Quad ρ h R (3*geo R N) c F) (hh : 0 < h) (hr : h ≤ R)
    (hn : 0 < N) (j : Axis) (σ : Equiv.Perm (Site M))
    (e : ∀ x, |ρ (σ x)-ρ x| ≤ h) :
    h^3 * (∑ x, (h⁻¹*(shade ρ R N (σ x) - shade ρ R N x))^2 * ‖F j (σ x)‖^2)
      ≤ 9*c/N := by
  refine le_trans ?_ (g.toll (hh.trans_le hr) hn j)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Equiv.sum_comp σ (fun x => Lattice.toll ρ R N x * ‖F j x‖^2)]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← neg_sub (shade ρ R N x),mul_neg,neg_sq]
  apply toll_le hh hr
  rw [abs_sub_comm]
  exact e x

#print axioms Quad.toll
#print axioms Quad.edge

end YMCS.Peak.Lattice
