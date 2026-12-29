import StripPositiveIndex
import StripSingular
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

variable {T A : Mat I} (F : Frame T) (G : Frame (Aᴴ * A))

def lmat := left F G * scale G.e

lemma weighted_trace (k : ℕ) :
    ‖(A * T^k).trace‖ ≤
    ∑ i, ∑ j, ‖lmat F G i j‖ * ‖right F G i j‖ * (√(G.e j) * F.e i ^ k) := by
  rw [read_trace F]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [read_diag F G,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => le_of_eq ?_)
  have u := restore _ G.e (gram_left F G) i j
  rw [← u,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (pow_nonneg (F.nn i) k)]
  unfold lmat
  ring

lemma live_trace {k : ℕ} (h : 0 < k) :
    ‖(A * T^k).trace‖ ≤
    ∑ i : Live F.e, ∑ j : Live G.e,
       ‖lmat F G i j‖ * ‖right F G i j‖ * (√(G.e j) * F.e i ^ k) := by
  refine (weighted_trace F G k).trans_eq ?_
  rw [omit_zero F.e F.nn _ (fun i hi => by simp [hi,zero_pow h.ne'])]
  exact sum_congr rfl fun i _ => omit_zero G.e G.nn _ (fun j hj => by simp [hj])

lemma cut_trace {s b p : ℝ} {k : ℕ} (h : 0 < k) (e : (s-1)*b = k)
    (a : exp p ≤ ‖(A * T^k).trace‖) :
    Nonempty (StripTrace (F.logs b) (G.logs (1/2)) s p) := by
  have m := bessel _ (scale_iso _ _ (gram_left F G))
  have v := bessel (right F G) (by rw [gram_right,Matrix.mul_one])
  refine ⟨⟨_,_,sub_bessel m,sub_bessel v,?_⟩⟩
  intro x j
  refine a.trans ((live_trace F G h).trans (le_trans ?_ (j univ univ)))
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_)
  simp only [Frame.logs,exp_add,← mul_assoc (s-1),e,exp_nat_mul,exp_log i.property]
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos r.property,mul_comm (log (G.e r))]
  rfl

end Cut
end
end YMCS.StripPrice
