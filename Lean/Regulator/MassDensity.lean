import PositiveTraces
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Laws
variable {N : Shape} {W : Laws N} {X Y : Laws M}

def mixture (W : Laws N) (Y : Laws M) (V : Field M) :=
  (Y.e V/W.zE + Y.p V/W.zP)/2

def normalized (W : Laws N) (Y : Laws M) (V : Field M) :=
  ‖Y.a V‖ / W.scale Y

lemma mixture_nn (w : W.positive) (h : Y.good) (V : Field M) : 0 ≤ W.mixture Y V :=
  div_nonneg (add_nonneg (div_nonneg (h V).left w.1.le)
    (div_nonneg (h V).right w.2.le)) (by norm_num)

lemma mixture_mono (w : W.positive) (d : (X.sub Y).good) (V : Field M) :
    W.mixture Y V ≤ W.mixture X V :=
  div_le_div_of_nonneg_right (add_le_add
    (div_le_div_of_nonneg_right (sub_nonneg.mp (d V).left) w.1.le)
    (div_le_div_of_nonneg_right (sub_nonneg.mp (d V).right) w.2.le)) (by norm_num)

theorem mixture_integrable (W : Laws N) (Y : Laws M) :
    Integrable (W.mixture Y) (prior M) :=
  ((Y.ie.div_const _).add (Y.ip.div_const _)).div_const _

theorem norm_eq {V : Field M} (h : Y.live V) :
    ‖Y.a V‖ = Real.exp (Y.loss V) * Real.sqrt (Y.e V * Y.p V) := by
  have a := norm_pos_iff.mpr h.1
  have p := mul_pos h.2.1 h.2.2
  symm
  apply (sq_eq_sq₀ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) a.le).mp
  rw [mul_pow,Real.sq_sqrt p.le,← Real.exp_nat_mul, Nat.cast_ofNat,log_loss h,
    Real.exp_sub,Real.exp_log (pow_pos a _),Real.exp_log p,div_mul_cancel₀ _ p.ne']

theorem normalized_eq {V : Field M} (h : Y.live V) :
    W.normalized Y V = Real.exp (Y.loss V - Y.loss 1) *
      Real.sqrt ((Y.e V/W.zE)*(Y.p V/W.zP)) := by
  rw [normalized,norm_eq h,scale,reference,Real.exp_sub,div_mul_div_comm,
    Real.sqrt_div (mul_nonneg h.2.1.le h.2.2.le),mul_div_mul_comm]

lemma amgm {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : Real.sqrt (a*b) ≤ (a+b)/2 := by
  have e := Real.sq_sqrt (mul_nonneg p q)
  nlinarith [sq_nonneg (a-b)]

theorem comparison (w : W.positive) (y : Y.good) {V : Field M} {b : ℝ}
    (h : Y.a V ≠ 0 → Y.loss V - Y.loss 1 ≤ b) :
    W.normalized Y V ≤ W.mixture Y V * Real.exp b := by
  by_cases a : Y.a V = 0
  · rw [normalized,a,norm_zero,zero_div]
    exact mul_nonneg (mixture_nn w y _) (Real.exp_pos _).le
  have d := alive y a
  rw [normalized_eq (W := W) d,mul_comm]
  exact mul_le_mul (amgm (div_nonneg d.2.1.le w.1.le) (div_nonneg d.2.2.le w.2.le))
    (Real.exp_le_exp.mpr (h a)) (Real.exp_pos _).le (mixture_nn w y V)

end Laws

end
end YMCS.Torus.Vacuum.Comparison
