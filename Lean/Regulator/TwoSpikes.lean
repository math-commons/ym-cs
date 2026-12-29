import PolarForce

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

open YMCS.FourierMinimum
variable {τ β : ℝ} {C : Cov M}

lemma single_term (hc : Positive C) (hb : 0 < β) (x y : Site M) (i j : Axis)
    (a b : ℂ) (q : Mode M) :
    (∑ k, (current C (normalized β (spike y j b)) q k *
      conj (normalized β (spike x i a) q k)).re) =
    ((β:ℂ) * (b*conj a) * (q (-(y-x))*mat C q i j) / Fintype.card (Site M)).re := by
  rw [sum_eq_single i]
  · rw [current_apply hc,sum_eq_single j]
    · rw [normalized_spike,normalized_spike,if_pos rfl,if_pos rfl,map_mul,map_mul,
        Complex.conj_ofReal,inv_char,neg_neg,neg_sub,sub_eq_add_neg,q.map_add_eq_mul]
      congr 1
      linear_combination mat C q i j * q x * q (-y) * b * conj a * scale_sq hb M
    · intro k _ h
      rw [normalized_spike,if_neg h,mul_zero]
    · simp
  · intro k _ h
    simp [normalized_spike,h]
  simp

theorem single_value (hc : Positive C) (hb : 0 < β) (x y : Site M) (i j : Axis)
    (a b : ℂ) :
    value β C (spike x i a + spike y j b) - value β C (spike x i a) -
      value β C (spike y j b) =
      2 * β * (b * conj a * kernel C (y-x) i j).re := by
  unfold value
  rw [normalized_add,mixed_pair hc]
  simp_rw [single_term hc hb]
  rw [← Complex.re_sum,← sum_div,← mul_sum,kernel,rowCoef,mul_assoc (2:ℝ),
    ← Complex.re_ofReal_mul β]
  congr 2
  ring
end
end YMCS.Torus.Schur.Window
