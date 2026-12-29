import PeakShiftKernel
/-!
# Two averages remove the displaced kernel from the backward equation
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
def twice (J : E →ₗ[ℝ] E) (v : I → E) := fun i => J (J (v i))

def error (h q b m r l : ℝ) := m * (q * (h*(b+m)*r)) + 2*b*l

omit [Fintype I] in
theorem Spread.diff_error (f : Spread A v w q) (p : Averager h A J b m)
    (hh : 0 < h) (hv : ∀ i, ‖v i‖ ≤ r) (hw : ∀ i, ‖w i‖ ≤ l) (i j : I) :
    ‖diff h (A i).symm (twice J v j) - J (J (diff h (A i).symm (w j)))‖ ≤
      error h q b m r l := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (diff h (A i).symm (J (J (w j)))) _).trans ?_
  refine add_le_add ?_ (((p.twice.back.moved i) _).trans
    (mul_le_mul_of_nonneg_left (hw j) (mul_nonneg (by norm_num) p.cost)))
  rw [norm_sub_rev,twice,← map_sub,← map_sub J]
  exact (p.back.deriv i _).trans (mul_le_mul_of_nonneg_left (f.first p hh hv j) p.high)

omit [Fintype I] in
theorem Spread.curl_error (f : Spread A v w q) (p : Averager h A J b m)
    (hh : 0 < h) (hv : ∀ i, ‖v i‖ ≤ r) (hw : ∀ i, ‖w i‖ ≤ l) (i j : I) :
    ‖curl h (backwards A) (twice J v) i j - J (J (curl h (backwards A) w i j))‖ ≤
      2 * error h q b m r l := by
  rw [curl,curl,map_sub,map_sub,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (f.diff_error p hh hv hw i j)
    (f.diff_error p hh hv hw j i))

#print axioms Spread.diff_error
#print axioms Spread.curl_error

end YMCS.Peak.Shift
