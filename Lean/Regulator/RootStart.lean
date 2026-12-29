import RootDecay
/-! Exponential locality at any stronger rate suffices for the
inhomogeneous terms. No constants from these terms enter the ratio. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

open YMCS.AnalyticHistory.Powers
variable {β τ D Z : ℝ} {F : Field (fine l M) → ℝ} {B : Branch l M β τ F}
    {P : Potential l M} {S : EdgeRows l M}

variable {t : ℝ} (f : AngleSlot M) (e i : AngleSlot (fine l M))
open VacuumDensity Mixed
variable {p : ℕ} {K : ℝ}

def envelope (r : ℝ) (u : AngleSlot N) (v : ListOf N p) :=
  ∏ j, exp (-r * apart u (v j))

def Radial (r K : ℝ) (T : Tensor N p) : Prop := ∀ u v, |T u v| ≤ K * envelope r u v

def initialPrice (r K : ℝ) (p : ℕ) := K * (buffer (4*r))^p * Mixed.volume (r/2)^p

lemma initial_nn (hr : 0 < r) (hk : 0 ≤ K) (p : ℕ) : 0 ≤ initialPrice r K p :=
  mul_nonneg (mul_nonneg hk (pow_nonneg (buffer_nn _) _))
    (pow_nonneg (volume_nonneg (half_pos hr)) _)

lemma square_tail (hr : 0 < r) (d : t ≤ r/6) (u j : AngleSlot N) :
    weight t (apart u j) * exp (-r * apart u j) ≤
      buffer (4*r) * Mixed.point u.1.1 (r/2) j := by
  have a := weight_exp (by positivity : 0 < 4*r) (by linarith : t ≤ 4*r/24) (apart_nn u j)
  refine (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  change _ = _ * exp (-(r/2)*gap u.1.1 j.1.1)
  rw [show gap u.1.1 j.1.1 = apart u j from dist_comm _ _]
  congr 2
  ring

lemma Radial.bound (hr : 0 < r) (hk : 0 ≤ K) (d : t ≤ r/6) {T : Tensor N p}
    (h : Radial r K T) : Bounded t (initialPrice r K p) T := by
  intro u
  have k := buffer_nn (4*r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Mixed.shell (half_pos hr) u.1.1 p)
    (show 0 ≤ K*buffer (4*r)^p by positivity))
  rw [rooted,mul_sum]
  apply sum_le_sum
  intro v _
  refine (mul_le_mul_of_nonneg_left (h u v) (w_pos _ _ _)).trans ?_
  rw [mul_left_comm,mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [weightAt,envelope,← prod_mul_distrib]
  refine (prod_le_prod (fun j _ => mul_nonneg (weight_nn _ _) (exp_pos _).le)
    (fun j _ => square_tail hr d u (v j))).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

lemma of_decay {L : Field N → ℝ} (hr : 0 < r) (hk : 0 ≤ K)
    (g : Mixed.Decay (p+1) r K β L) :
    Radial (r/(3*(p+1:ℝ))) K (coeff p β L) := by
  intro u v
  refine (g (prepend u v)).trans (mul_le_mul_of_nonneg_left ?_ hk)
  rw [envelope,← Real.exp_sum,exp_le_exp]
  let m : ℝ := diameter (prepend u v)
  let s := r/(3*(p+1:ℝ))
  have ps : 0 < s := by unfold s; positivity
  have k (i : Fin p) : apart u (v i) ≤ 3*m := separation (prepend u v) i.succ 0
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonpos_left (k i) (neg_nonpos.mpr ps.le)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change -r*m ≤ _
  have n : 0 ≤ m := Nat.cast_nonneg _
  have e : s*(3*(p+1:ℝ)) = r := div_mul_cancel₀ _ (by positivity)
  calc
    _ = -(s*(3*(p+1:ℝ)))*m := by rw [e]
    _ ≤ _ := by linarith [mul_nonneg ps.le n]

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
