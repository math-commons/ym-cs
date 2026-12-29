import FiveInteger

/-! Explicit sufficient thresholds and a logarithmic bound for the common count. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

variable {F : Box} {D : ℕ} {x y : ℝ}

def Small (F : Box) (D : ℕ) :=
  128*delta F*((D:ℝ)+1) ≤ 1 ∧ exp (logB F) ≤ (D:ℝ)+1/4

lemma exp_estimate {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2) : exp x ≤ 1+2*x := by
  have u : x < 1 := by linarith
  refine (exp_bound_div_one_sub_of_interval a u).trans ((div_le_iff₀ (by linarith : 0 < 1-x)).mpr ?_)
  nlinarith

lemma Small.bounds (p : Small F D) (w : Curved F) :
    errorRatio F ≤ 64*delta F ∧ errorRatio F ≤ 1/2 ∧
    errorRatio F * ((D:ℝ)+1/2) < 1/2 ∧
    exp (logB F+4*delta F) < (D:ℝ)+1/2 := by
  have a := w.nonneg
  have t := p.1
  have g : 0 ≤ (D:ℝ) := by positivity
  have d : 128*delta F ≤ 1 := by nlinarith only [t,mul_nonneg a g]
  have e : errorRatio F ≤ 64*delta F := by
    unfold errorRatio
    linarith only [exp_estimate (x := 8*delta F) (by linarith) (by linarith)]
  refine ⟨e,by linarith,?_,?_⟩
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right e (by positivity)) ?_
    rcases a.eq_or_lt with v|v
    · rw [← v]
      norm_num
    nlinarith only [t,v]
  rw [exp_add]
  refine lt_of_le_of_lt (mul_le_mul p.2
    (exp_estimate (x := 4*delta F) (by linarith) (by linarith)) (exp_pos _).le
    (by positivity)) ?_
  nlinarith only [a,t]

lemma log_ratio {d n r : ℝ} (hd : 0 < d) (hn : 0 < n)
    (h : |d-n| ≤ r*n) (hr : r ≤ 1/2) : |log n-log d| ≤ 2*r := by
  have p := abs_le.mp h
  have z : 0 ≤ r := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hn
  have s : n ≤ 2*d := by nlinarith only [p.1,mul_le_mul_of_nonneg_right hr hn.le]
  have a := log_le_sub_one_of_pos (div_pos hn hd)
  have b := log_le_sub_one_of_pos (div_pos hd hn)
  rw [Real.log_div hn.ne' hd.ne'] at a
  rw [Real.log_div hd.ne' hn.ne'] at b
  have u : n/d ≤ 1+2*r := (div_le_iff₀ hd).mpr (by
    nlinarith only [p.1,mul_le_mul_of_nonneg_left s z])
  have v : d/n ≤ 1+r := (div_le_iff₀ hn).mpr (by linarith only [p.2])
  exact abs_le.mpr ⟨by linarith only [b,v,z], by linarith only [a,u]⟩

def Common (F : Box) (d : ℕ) : Prop :=
  ∀ x ∈ band, ∀ y ∈ band,
    |(2*F 1 x y-F 2 x y)-log (d:ℝ)| ≤ 128*delta F

theorem Trace.common (w : Trace F) (c : ContinuousOn (onSquare F) square)
    (p : Small F D) : ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ Common F d := by
  obtain ⟨a,b,h,s⟩ := p.bounds w.curved
  obtain ⟨d,q,t,z⟩ := w.common_count c h s
  refine ⟨d,q,t,?_⟩
  intro x hx y hy
  have u := log_ratio (by exact_mod_cast q : (0:ℝ) < d)
    (show 0 < purityInv F x y from exp_pos _) (z x hx y hy).1 b
  rw [purityInv,Real.log_exp] at u
  exact u.trans (by linarith only [a])

end YMCS.Five
end
