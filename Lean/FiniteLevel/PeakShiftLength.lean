import PeakShiftResult
/-!
# A common scale for smoothing, derivative costs, and curvature leakage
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
def rate (I : Type) [Fintype I] (c : ℝ) := 2 * Fintype.card I * c + 2

lemma choose_length (hh : 0 < h) (ht : 0 < t) (small : t ≤ 1) (low : h ≤ t^3) :
    ∃ n : ℕ, 0 < n ∧ t ≤ n*h ∧ n*h ≤ 2*t := by
  obtain ⟨n,hn,high⟩ := show ∃ n : ℕ, t/h ≤ n ∧ (n:ℝ) < t/h + 1 from
    ⟨_,Nat.le_ceil _,Nat.ceil_lt_add_one (by positivity)⟩
  have plus : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  refine ⟨n,by exact_mod_cast plus,(div_le_iff₀ hh).mp hn,?_⟩
  have h₀ := low.trans (pow_le_of_le_one ht.le small (by norm_num : (3:ℕ) ≠ 0))
  have e := mul_lt_mul_of_pos_right high hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at e
  linarith only [h₀,e]

theorem average_prices (I : Type) [Fintype I] (ht : 0 < t) (small : t ≤ 1) (hc : 0 ≤ c)
    (lo : t ≤ n*h) (hi : n*h ≤ 2*t) :
    loss I n h c ≤ rate I c*t ∧
      (loss I n h c + 2/(n*h))*t ≤ rate I c ∧
      (loss I n h c + (loss I n h c + 2/(n*h)))*t ≤ 2*rate I c := by
  have count := Nat.cast_nonneg (α:=ℝ) (Fintype.card I)
  have nh := ht.trans_le lo
  have l₀ : loss I n h c ≤ 2*Fintype.card I*c*t := by
    unfold loss
    linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg count hc)]
  have first : loss I n h c ≤ rate I c*t := by
    unfold rate; linarith only [l₀,ht]
  have high : loss I n h c * t ≤ 2*Fintype.card I*c := by
    have y := mul_le_mul_of_nonneg_right l₀ ht.le
    nlinarith only [y,mul_le_mul_of_nonneg_left (show t^2 ≤ 1 from pow_le_one₀ ht.le small)
      (show 0 ≤ 2*(Fintype.card I:ℝ)*c by positivity)]
  have d₀ : 2/(n*h)*t ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ nh]
    exact mul_le_mul_of_nonneg_left lo (by norm_num)
  refine ⟨first,?_,?_⟩ <;> unfold rate <;> linarith only [high,d₀]

#print axioms choose_length
#print axioms average_prices

end YMCS.Peak.Shift
