import PeakShiftError
/-!
# Local residual estimates for the staggered smoothed curvature
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
variable {w : I → E} {l : ℝ}
def test (A : I → E ≃ₗᵢ[ℝ] E) (J : E →ₗ[ℝ] E) (v : I → E) :=
  starField A (twice J v)

def bianchi (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :=
  ∑ i, diff h (A i) (v i)

theorem Averager.div_error (p : Averager h A J b m) (hv : ∀ i, ‖v i‖ ≤ r) :
    ‖div h A (test A J v) + J (J (bianchi h A v))‖ ≤ Fintype.card I * (2*b*r) := by
  rw [test,star_div,bianchi,map_sum,map_sum,neg_add_eq_sub,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, 2*b*r := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_sub_rev]
      exact ((p.twice.moved i) (v i)).trans
        (mul_le_mul_of_nonneg_left (hv i) (mul_nonneg (by norm_num) p.cost))
    _ = _ := by simp [nsmul_eq_mul]

omit [Fintype I] in
theorem Averager.twice_le (p : Averager h A J b m) (hv : ∀ i, ‖v i‖ ≤ r) (i : I) :
    ‖Shift.twice J v i‖ ≤ r := (p.twice.short _).trans (hv i)

omit [Fintype I] in
theorem Spread.test_error (f : Spread A v w q) (p : Averager h A J b m)
    (hh : 0 < h) (hc : 0 ≤ c) (hv : ∀ i, ‖v i‖ ≤ r) (hw : ∀ i, ‖w i‖ ≤ l) (i j : I)
    (curve : Curved h (A i) (A j) c) :
    ‖curl h A (test A J v) i j + A i (A j (J (J (curl h (backwards A) w i j))))‖ ≤
      h*(2*(c*r)) + 2*error h q b m r l := by
  let F := curl h (backwards A) (twice J v) i j
  let U := J (J (curl h (backwards A) w i j))
  have z₀ : ‖A i (A j F) - A i (A j U)‖ ≤ 2*error h q b m r l := by
    rw [← map_sub,← map_sub,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact f.curl_error p hh hv hw i j
  have z₁ : ‖curl h A (test A J v) i j + A i (A j F)‖ ≤ h*(2*(c*r)) := by
    unfold test F
    rw [star_curl hh,norm_smul,Real.norm_eq_abs,abs_of_pos hh,two_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hh.le
    · exact (curve _).trans (mul_le_mul_of_nonneg_left (p.twice_le hv i) hc)
    refine (curve _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [LinearIsometryEquiv.norm_map]
    exact p.twice_le hv j
  have a₁ := (norm_sub_le _ _).trans (add_le_add z₁ z₀)
  rw [show ∀ X Y Z : E, X + Y - (Y - Z) = X + Z by intros; abel] at a₁
  exact a₁

#print axioms Averager.div_error
#print axioms Spread.test_error

end YMCS.Peak.Shift
