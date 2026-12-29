import ExteriorCuts
/-! Dyadic iteration with an arbitrary finite rank ceiling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {m : ℕ} {s : ℝ}

variable {M : ℝ}

def allowance (r : ℕ) (M t : ℝ) := exp (-(r:ℝ)*M*t) / cost r ^ 4

lemma cost_pos (r : ℕ) : 0 < cost r := one_pos.trans_le (cost_one r)

lemma allowance_pos (r : ℕ) (M t : ℝ) : 0 < allowance r M t :=
  div_pos (exp_pos _) (pow_pos (cost_pos r) _)

lemma allowance_small (hr : 0 < r) (hm : 0 < M) (ht : 0 < t) :
    cost r * (cost r * allowance r M t) < 1 := by
  have q := cost_pos r
  have e : exp (-(r:ℝ)*M*t) < 1 := exp_lt_one_iff.mpr (by
    have v : (0:ℝ) < r := by exact_mod_cast hr
    rw [neg_mul,neg_mul]
    exact neg_lt_zero.mpr (by positivity))
  have d := e.trans_le (one_le_pow₀ (cost_one r) (n := 2))
  unfold allowance
  field_simp
  simpa only [neg_mul] using d

lemma allowance_double (r : ℕ) (M t : ℝ) :
    allowance r M (2*t) = (cost r * (cost r * allowance r M t))^2 := by
  have q := cost_pos r
  unfold allowance
  rw [show -(r:ℝ)*M*(2*t) = -(r:ℝ)*M*t + -(r:ℝ)*M*t by ring,exp_add]
  field_simp

namespace Spectrum
variable (S : Spectrum F)

lemma enlarged (hr : 0 < r) (ht : 0 < t) (he : 0 ≤ ε)
    (e : cost r * (cost r * ε) < 1) (h : S.test r t ε)
    (hx : x ∈ Set.Icc 1 (4*degree r)) (hy : y ∈ Set.Icc 1 (4*degree r)) :
    S.value r t x y ≤ cost r * (cost r * ε) := by
  have u := mul_nonneg (cost_pos r).le he
  have a := lt_of_le_of_lt (le_mul_of_one_le_left u (cost_one r)) e
  apply S.row_step ht (one_pos.trans_le hy.1) hr u e _ _ hx
  · intro z hz
    exact S.row_step ht (one_pos.trans_le hz.1) hr he a (h z hz)
      (fun i j => h i j z hz) hy
  intro z hz
  exact S.col_step ht (one_pos.trans_le hz.1) hr he a
    (fun i j => h i j z hz) (h z hz) hy

theorem doubling (hr : 0 < r) (ht : 0 < t) (hm : 0 < M)
    (h : S.test r t (allowance r M t)) : S.test r (2*t) (allowance r M (2*t)) := by
  intro x hx y hy
  have i : 2*x ∈ Set.Icc 1 (4*degree r) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have j : 2*y ∈ Set.Icc 1 (4*degree r) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have v := S.enlarged hr ht (allowance_pos _ _ _).le (allowance_small hr hm ht) h i j
  have e := S.heat _ _ (mul_pos (one_pos.trans_le i.1) ht)
    (mul_pos (one_pos.trans_le j.1) ht)
  rw [allowance_double,value,show x*(2*t) = 2*x*t by ring,show y*(2*t) = 2*y*t by ring]
  exact (thermal_double e ht _).trans (pow_le_pow_left₀
    (u_nn (thermal_list e ht) _) v _)

theorem dyadic (hr : 0 < r) (ht : 0 < t) (hm : 0 < M)
    (h : S.test r t (allowance r M t)) (n : ℕ) :
    S.test r (2^n*t) (allowance r M (2^n*t)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact S.doubling hr (by positivity) hm ih

end Spectrum

end Exterior
end YMCS.Five
end
