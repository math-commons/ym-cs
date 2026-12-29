import RootError
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Extracting actual moments at a fixed cutoff

The density W can be complex. Its variation and the magnitude of
each observable need only be finite in this box. Neither enters the
coefficient bound.
-/

namespace YMCS.MarkedIntegral

open MeasureTheory Finset
open scoped Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {A B W : Ω → ℂ}
  {ν : Measure Ω}

structure Bounded (A : Ω → ℂ) : Prop where
  meas : Measurable A
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖A x‖ ≤ C

theorem times (h : Integrable W ν) (b : Bounded A) :
    Integrable (fun x => W x * A x) ν := by
  obtain ⟨_,_,bound⟩ := b.bound
  exact h.mul_bdd b.meas.aestronglyMeasurable (Filter.Eventually.of_forall bound)

theorem product (a : Bounded A) (b : Bounded B) : Bounded (fun x => A x*B x) := by
  obtain ⟨C,hC,f⟩ := a.bound
  obtain ⟨D,hD,g⟩ := b.bound
  refine ⟨a.meas.mul b.meas,C*D,mul_nonneg hC hD,fun x => ?_⟩
  exact (norm_mul _ _).le.trans (mul_le_mul (f x) (g x) (norm_nonneg _) hC)

theorem weight (a : Bounded A) (z : ℂ) :
    Bounded (fun x => Complex.exp (z*A x)) := by
  obtain ⟨C,_,f⟩ := a.bound
  refine ⟨(measurable_const.mul a.meas).cexp,Real.exp (‖z‖*C),(Real.exp_pos _).le,
    fun x => (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f x) (norm_nonneg _)

def response (ν : Measure Ω) (W A : Ω → ℂ) (z : ℂ) :=
  ∫ x, W x * Complex.exp (z*A x) ∂ν

theorem derivative (h : Integrable W ν) (a : Bounded A) (z : ℂ) :
    HasDerivAt (response ν W A) (response ν (fun x => W x * A x) A z) z := by
  obtain ⟨C,hC,f⟩ := a.bound
  let F (w : ℂ) (x : Ω) := W x * Complex.exp (w*A x)
  let G (w : ℂ) (x : Ω) := W x * A x * Complex.exp (w*A x)
  have d (x : Ω) (w : ℂ) : HasDerivAt (fun u => F u x) (G w x) w := by
    have v := (((hasDerivAt_id' w).mul_const (A x)).cexp).const_mul (W x)
    unfold F G
    convert v using 1 <;> first | rfl | ring
  have b (x : Ω) (w : ℂ) (hw : w ∈ Metric.ball z 1) :
      ‖G w x‖ ≤ ‖W x * A x‖ * Real.exp ((‖z‖+1)*C) := by
    unfold G
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    have l : ‖w‖ ≤ ‖z‖+1 := by
      have e := norm_sub_norm_le w z
      have l := Metric.mem_ball.mp hw
      rw [dist_eq_norm] at l
      linarith
    exact mul_le_mul l (f x) (norm_nonneg _) (by positivity)
  have it (u : ℂ) : Integrable (F u) ν := times h (weight a u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall fun u => (it u).aestronglyMeasurable)
    (it z) (times (times h a) (weight a z)).aestronglyMeasurable
    (Filter.Eventually.of_forall b) ((times h a).norm.mul_const _)
    (Filter.Eventually.of_forall fun x w _ => d x w)).2

theorem unit (ν : Measure Ω) (W A : Ω → ℂ) :
    response ν W A 0 = ∫ x, W x ∂ν := by simp [response]

variable {U : Ω → ℂ} {c : ℂ} {ε : ℝ}

theorem first (w : Integrable W ν) (u : Integrable U ν) (a : Bounded A)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖response ν W A z - c * response ν U A z‖ ≤ ε) :
    ‖(∫ x, W x*A x ∂ν) - c * (∫ x, U x*A x ∂ν)‖ ≤ ε := by
  have d (z : ℂ) := (derivative w a z).sub ((derivative u a z).const_mul c)
  have smooth : Differentiable ℂ (fun z => response ν W A z - c * response ν U A z) :=
    fun z => (d z).differentiableAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) zero_lt_one
    smooth.diffContOnCl (fun z hz => bound z (by simpa [Metric.mem_sphere] using hz))
  change ‖deriv (response ν W A - fun z => c * response ν U A z) 0‖ ≤ ε / 1 at h
  rw [(d 0).deriv,unit,unit,div_one] at h
  exact h

variable {τ : Type*} (F : τ → Ω → ℂ) (b : ∀ i, Bounded (F i))

def tilt (s : Finset τ) (z : τ → ℂ) (x : Ω) := ∏ i ∈ s, Complex.exp (z i * F i x)

include b in
theorem bounded (s : Finset τ) (z : τ → ℂ) : Bounded (tilt F s z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : tilt F ∅ z = (fun _ => 1) := by funext; simp [tilt]
    rw [e]
    exact ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩
  | @insert i s hi ih =>
    have e : tilt F (insert i s) z = (fun x => Complex.exp (z i * F i x) * tilt F s z x) := by
      funext; simp only [tilt,prod_insert hi]
    rw [e]
    exact product (weight (b i) (z i)) ih

theorem scan [DecidableEq τ] {i : τ} {s : Finset τ} (hi : i ∉ s)
    (z : τ → ℂ) (t : ℂ) (g : τ → ℂ → ℂ) :
    (∏ j ∈ insert i s, g j (Function.update z i t j)) =
      g i t * ∏ j ∈ s, g j (z j) := by
  rw [prod_insert hi,Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

include b in
theorem extract (s : Finset τ) (w : Integrable W ν) (u : Integrable U ν)
    (bound : ∀ z : τ → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖(∫ x, W x * tilt F s z x ∂ν) - c * ∏ i ∈ s, response ν U (F i) (z i)‖ ≤ ε) :
    ‖(∫ x, W x * ∏ i ∈ s, F i x ∂ν) - c * ∏ i ∈ s, ∫ x, U x * F i x ∂ν‖ ≤ ε := by
  classical
  induction s using Finset.induction_on generalizing W c with
  | empty => simpa [tilt] using bound (fun _ => 1) (fun _ => norm_one)
  | @insert i s hi ih =>
    have work (z : τ → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
        ‖(∫ x, W x * F i x * tilt F s z x ∂ν) -
          (c * (∫ x, U x * F i x ∂ν)) * ∏ j ∈ s, response ν U (F j) (z j)‖ ≤ ε := by
      have e (x : Ω) : W x * F i x * tilt F s z x = W x * tilt F s z x * F i x :=
        mul_right_comm _ _ _
      simp_rw [e]
      rw [mul_right_comm c]
      apply first (times w (bounded F b s z)) u (b i)
      intro t ht
      have change (j : τ) : ‖Function.update z i t j‖ = 1 := by
        by_cases h : j = i
        · simpa [h]
        rw [Function.update_of_ne h,hz]
      have use := bound _ change
      have left (x : Ω) : W x * tilt F (insert i s) (Function.update z i t) x =
          W x * tilt F s z x * Complex.exp (t * F i x) := by
        rw [tilt,scan hi z t (fun j y => Complex.exp (y * F j x)),tilt]
        ring
      simp_rw [left] at use
      rw [scan hi z t (fun j y => response ν U (F j) y),← mul_assoc,mul_right_comm c] at use
      exact use
    have result := ih (times w (b i)) work
    simp only [prod_insert hi,← mul_assoc]
    exact result

end
end YMCS.MarkedIntegral
