import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Cancellation for two curl covariances separated by a kernel

Apply to each fixed choice of internal indices. Use p = 2 + θ and let
t be the larger scale. No homogeneity or symmetry of either covariance
is needed. Only the smaller leg needs cancellation.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace YMCS.CloverTail.Convolution

def weight (p t u : ℝ) := (1 + u/t)^p
def power (p v : ℝ) := ((1+v)^p)⁻¹
def bump (p t v : ℝ) := if v < t then (1+t/(1+v))^p else 0

variable {t p u v w r : ℝ}

lemma weight_pos (ht : 0 < t) (hu : 0 ≤ u) : 0 < weight p t u := by
  unfold weight
  positivity

lemma bump_nonneg (ht : 0 < t) (hv : 0 ≤ v) : 0 ≤ bump p t v := by
  unfold bump
  split <;> positivity

theorem transfer (hp : 0 ≤ p) (ht : 0 < t) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : r ≤ u+v+w) :
    (t+r)^p * power p v ≤
      weight p t u * weight p t w * ((2:ℝ)^p + bump p t v) := by
  have k : (t+r)/(1+v) ≤ (1+u/t)*(1+w/t)*(1+t/(1+v)) := by
    apply (div_le_iff₀ (by positivity : 0 < 1+v)).mpr
    have a : t+r ≤ (1+u/t)*(1+w/t)*(1+v+t) := by
      calc
        t+r ≤ t+(u+v+w) := by linarith
        _ ≤ (1+u/t)*(1+w/t)*(1+v+t) := by
          field_simp
          nlinarith [mul_nonneg hu hw, mul_nonneg hv hw, mul_nonneg hu hv,
            mul_nonneg (mul_nonneg hu hw) hv, mul_nonneg (mul_nonneg hu hw) ht.le,
            mul_nonneg (mul_nonneg hu hv) ht.le, mul_nonneg (mul_nonneg hv hw) ht.le]
    rw [mul_assoc _ (1+t/(1+v)), add_mul (1:ℝ) (t/(1+v)), one_mul,
      div_mul_cancel₀ _ (by positivity : 1+v ≠ 0)]
    exact a
  have d : (1+t/(1+v))^p ≤ (2:ℝ)^p + bump p t v := by
    unfold bump
    split
    · exact le_add_of_nonneg_left (by positivity)
    · rename_i hv'
      rw [add_zero]
      apply Real.rpow_le_rpow (by positivity) _ hp
      have : t/(1+v) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+v)).mpr (by linarith)
      linarith
  have e := Real.rpow_le_rpow (by positivity) k hp
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),div_eq_mul_inv] at e
  exact e.trans (mul_le_mul_of_nonneg_left d (by positivity))

variable {ι : Type} [Fintype ι] {d : ι → ι → ℝ} {x y : ι} {G : ι → ℝ}
    {mass cap vol : ℝ}

theorem larger (hp : 0 ≤ p) (ht : 0 < t) (dn : ∀ i j, 0 ≤ d i j)
    (hb : ∀ i, ∑ j, bump p t (d i j) ≤ vol)
    (hc : ∀ j, |G j| * weight p t (d j y) ≤ cap) (hc₀ : 0 ≤ cap)
    (hm : ∑ j, |G j| * weight p t (d j y) ≤ mass)
    (i : ι) (hu : 0 ≤ u) (h : ∀ j, d x y ≤ u + d i j + d j y) :
    ∑ j, (t + d x y)^p * power p (d i j) * |G j| ≤
        weight p t u * ((2:ℝ)^p * mass + cap * vol) := by
  have a := weight_pos (p:=p) ht hu
  calc
    _ ≤ ∑ j, weight p t u * ((2:ℝ)^p * (|G j| * weight p t (d j y)) +
        cap * bump p t (d i j)) := by
      apply sum_le_sum
      intro j _
      refine (mul_le_mul_of_nonneg_right
        (transfer hp ht (dn _ _) hu (dn _ _) (dn _ _) (h j)) (abs_nonneg (G j))).trans ?_
      have q := mul_le_mul_of_nonneg_right (hc j) (bump_nonneg (p:=p) ht (dn i j))
      linarith only [mul_le_mul_of_nonneg_left q a.le]
    _ = weight p t u * ((2:ℝ)^p * (∑ j, |G j| * weight p t (d j y)) +
        cap * (∑ j, bump p t (d i j))) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ a.le
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_left (hb i) hc₀)

#print axioms transfer
#print axioms larger

variable {F H : ι → ℝ} {K : ι → ι → ℝ} {moment : ℝ}

theorem cancel (h : ∑ i, F i = 0) (x : ι) (K : ι → ι → ℝ) (G : ι → ℝ) :
    ∑ i, ∑ j, F i * K i j * G j = ∑ i, ∑ j, F i * (K i j - K x j) * G j := by
  simp only [mul_sub,sub_mul,sum_sub_distrib]
  conv_rhs =>
    rhs
    rw [sum_comm]
  simp only [← sum_mul,h,zero_mul,sum_const_zero,sub_zero]

/-- H i bounds the Hölder numerator at i, including the kernel constant.
    The local sum vol is O(t³) in 3D when p < 3. The factor cap is O(t⁻³).
    The only small-scale price is moment, of order s^θ. -/
theorem convolution (hp : 0 ≤ p) (ht : 0 < t) (dn : ∀ i j, 0 ≤ d i j)
    (tri : ∀ i j k, d i k ≤ d i j + d j k)
    (hb : ∀ i, ∑ j, bump p t (d i j) ≤ vol)
    (hc : ∀ j, |G j| * weight p t (d j y) ≤ cap) (hc₀ : 0 ≤ cap)
    (hm : ∑ j, |G j| * weight p t (d j y) ≤ mass) (hm₀ : 0 ≤ mass) (hv₀ : 0 ≤ vol)
    (hF : ∑ i, F i = 0) (hH : ∀ i, 0 ≤ H i)
    (hh : ∑ i, |F i| * H i * weight p t (d x i) ≤ moment)
    (hk : ∀ i j, |K i j - K x j| ≤ H i * (power p (d i j) + power p (d x j))) :
    (t + d x y)^p * |∑ i, ∑ j, F i * K i j * G j| ≤
      2 * moment * ((2:ℝ)^p * mass + cap * vol) := by
  let D := (t + d x y)^p
  have D₀ : 0 ≤ D := Real.rpow_nonneg (add_nonneg ht.le (dn _ _)) _
  let M := (2:ℝ)^p * mass + cap * vol
  have M₀ : 0 ≤ M := by unfold M; positivity
  have single (i : ι) : D * |∑ j, F i * (K i j - K x j) * G j| ≤
      2 * (|F i| * H i * weight p t (d x i)) * M := by
    have sum (k : ι) (a : ∀ j, d x y ≤ d x i + d k j + d j y) :
        ∑ j, D * power p (d k j) * |G j| ≤ weight p t (d x i) * M :=
      larger hp ht dn hb hc hc₀ hm k (dn _ _) a
    have e := sum i fun j => by linarith only [tri x i j,tri x j y]
    have f := sum x fun j => by linarith only [dn x i,tri x j y]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) D₀).trans ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ j, |F i| * H i * (D * power p (d i j) * |G j| +
            D * power p (d x j) * |G j|) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_mul]
        have g := mul_le_mul_of_nonneg_left (hk i j)
          (show 0 ≤ D * |F i| * |G j| by positivity)
        linarith only [g]
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib]
        have g := mul_le_mul_of_nonneg_left (add_le_add e f)
          (mul_nonneg (abs_nonneg (F i)) (hH i))
        linarith only [g]
  rw [cancel hF x K G]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) D₀).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => single i)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) M₀

#print axioms cancel
#print axioms convolution
end YMCS.CloverTail.Convolution
end
