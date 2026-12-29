import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The common event form of Chapter 5 (3b), the terminal reverse triangle
estimate and transfer to the normalized event. The density and moment
estimates used as hypotheses are separate analytic problems.
-/

open MeasureTheory Real

namespace YMCS.AbsoluteMass

private theorem exp_chord (t z : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    exp (t*z) ≤ 1-t + t*exp z := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ z)
    (sub_nonneg.mpr hu) ht (sub_add_cancel 1 t)
  simpa [smul_eq_mul] using h

/-- h is the arithmetic mean of the two positive normalized densities,
p is h times a test in [0,1]. The exponential weight is paid for
with a convex combination of the event and the energy moment. -/
theorem pointwise {p h y W A T D t : ℝ} (hp : 0 ≤ p) (hph : p ≤ h)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hw : W ≤ p * exp (A + t*y)) :
    W ≤ (exp (A+t*T-(1-t)*D) * ((1-t) * exp D)) * p +
        (exp (A+t*T-(1-t)*D) * (t * exp (-T))) * (h * exp y) := by
  let b := exp (A+t*T-(1-t)*D)
  calc
    W ≤ p * exp (A + t*y) := hw
    _ = p * (b * (exp D * exp (t * (y - T - D)))) := by
      unfold b
      rw [← exp_add, ← exp_add]
      ring_nf
    _ ≤ p * (b * (exp D * (1-t + t * exp (y-T-D)))) := by
      gcongr
      exact exp_chord _ _ ht hu
    _ = (b * ((1-t) * exp D)) * p + (b * (t * exp (-T))) * (p * exp y) := by
      rw [show y-T-D = y + -T + -D by ring, exp_add, exp_add, exp_neg D]
      field_simp
    _ ≤ _ := by
      change _ ≤ (b * ((1-t) * exp D)) * p + (b * (t * exp (-T))) * (h * exp y)
      gcongr

/-- A common e^(-D) bound under the two positive laws suffices. The
positive laws may have total mass less than one. D=0 gives absolute mass. -/
theorem event {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {p h y W : ι → ℝ} {A T D t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hp : ∀ x, 0 ≤ p x) (hph : ∀ x, p x ≤ h x)
    (hw : ∀ x, W x ≤ p x * exp (A + t*y x))
    (iw : Integrable W μ) (ip : Integrable p μ)
    (ih : Integrable (fun x => h x * exp (y x)) μ)
    (prob : (∫ x, p x ∂μ) ≤ exp (-D))
    (moment : (∫ x, h x * exp (y x) ∂μ) ≤ exp T) :
    (∫ x, W x ∂μ) ≤ exp (A+t*T-(1-t)*D) := by
  let b := exp (A+t*T-(1-t)*D)
  let c := b * ((1-t) * exp D)
  let d := b * (t * exp (-T))
  have hc : 0 ≤ c := by unfold c b; have := sub_nonneg.mpr hu; positivity
  have hd : 0 ≤ d := by unfold d b; positivity
  have m := integral_mono iw ((ip.const_mul c).add (ih.const_mul d))
    (fun x => pointwise (hp x) (hph x) ht hu (hw x))
  simp only [Pi.add_apply, integral_add (ip.const_mul c) (ih.const_mul d),
    integral_const_mul] at m
  refine m.trans ((add_le_add (mul_le_mul_of_nonneg_left prob hc)
    (mul_le_mul_of_nonneg_left moment hd)).trans ?_)
  unfold c d b
  rw [exp_neg D, exp_neg T]
  field_simp
  exact le_of_eq (by ring)

/-- The complex terminal comparison does not require the reference phase
to be zero. The error on the outer ring is measured against total variation. -/
theorem terminal {E : Type*} [SeminormedAddCommGroup E]
    {z inner stop ref : E} {M V : ℝ}
    (href : ‖ref‖ = M) (small : ‖inner - ref‖ ≤ M / 10)
    (tail : ‖stop - inner‖ ≤ V / 10) (mass : V ≤ 11*M/10 + V/10)
    (steps : ‖z - stop‖ ≤ M / 9) :
    V ≤ 11*M/9 ∧ 7*M/9 ≤ ‖stop‖ ∧ 2*M/3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4*M/3 := by
  have a := norm_sub_norm_le inner ref
  have a' := norm_sub_norm_le ref inner
  rw [norm_sub_rev ref inner] at a'
  have b := norm_sub_norm_le stop inner
  have b' := norm_sub_norm_le inner stop
  rw [norm_sub_rev inner stop] at b'
  have c := norm_sub_norm_le z stop
  have c' := norm_sub_norm_le stop z
  rw [norm_sub_rev stop z] at c'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Calibrate a normalized event by the log ratio at the reporting grid.
The coefficient Vc already includes the physical volume. -/
theorem calibrated {I M Z A T D t β B Vc : ℝ}
    (hz : 0 < Z) (hm : 0 < M) (hd : 0 ≤ D) (ht : t ≤ 1/2)
    (ev : I / M ≤ exp (A+t*T-(1-t)*D))
    (cal : log (M/Z) + A + t*T ≤ B + Vc*β) :
    I / Z ≤ exp (B + Vc*β - D/2) := by
  calc
    _ = (I / M) * (M / Z) := by field_simp
    _ ≤ exp (A+t*T-(1-t)*D) * (M / Z) :=
      mul_le_mul_of_nonneg_right ev (by positivity)
    _ = exp (A+t*T-(1-t)*D + log (M/Z)) := by
      rw [exp_add, exp_log (by positivity)]
    _ ≤ _ := exp_le_exp.mpr (by nlinarith)

/-- Grid 0 is the terminal grid of the reference box. B increases toward
the ultraviolet, R is log of the comparison mass divided by the physical
trace on that box. The lower bound on the dilation is 1+a. -/
theorem reference {B R : ℕ → ℝ} {n : ℕ} {a C v K : ℝ}
    (ha : 0 < a) (hc : 0 ≤ C) (hv : 0 ≤ v)
    (pos : ∀ j ≤ n, 0 < B j)
    (grow : ∀ j < n, (1+a)*B j ≤ B (j+1))
    (base : R 0 ≤ K)
    (step : ∀ j < n, R (j+1) - R j ≤ C * (v * B j ^ 3) / B j ^ 2) :
    R n ≤ K + (C/a) * v * B n := by
  have aux : ∀ j ≤ n, R j ≤ K + (C/a) * v * B j := by
    intro j hj
    induction j with
    | zero =>
      have hb := pos 0 hj
      exact base.trans (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      have hj' : j < n := hj
      have hpos := pos j hj'.le
      have h := step j hj'
      rw [show C * (v * B j ^ 3) / B j ^ 2 = C * v * B j by field_simp] at h
      have h' : C * v * B j ≤ (C/a)*v * (B (j+1) - B j) := by
        calc
          _ = (C/a)*v * (a * B j) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [grow j hj']) (by positivity)
      linarith only [ih hj'.le, h, h']
  exact aux n le_rfl

/-- One-sided version of (6a) for a common positive probability bound.
The target volume in units of g³ is w*v. The three pressure differences
are multiplied by the target volume. Only the physical count N (in log
units) is used in transferring the estimate. No bound for the target
absolute mass or for its ratio to the physical trace is assumed. -/
theorem target_event {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {p h y W : ι → ℝ} {A T D t I M Z : ℝ}
    {B R : ℕ → ℝ} {n : ℕ} {a C v K L w J N e dE dP dA q : ℝ}
    (ha : 0 < a) (hc : 0 ≤ C) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (pos : ∀ j ≤ n, 0 < B j)
    (grow : ∀ j < n, (1+a)*B j ≤ B (j+1))
    (base : R 0 ≤ K)
    (step : ∀ j < n, R (j+1) - R j ≤ C * (v * B j ^ 3) / B j ^ 2)
    (hz : 0 < Z) (hm : 0 < M)
    (transfer : log (M/Z) = w*R n + e + (dE+dP)/2 - dA)
    (cover : e ≤ w*J) (eMono : dE ≤ 0) (pMono : dP ≤ 0) (secant : -7*w*N ≤ dA)
    (hd : 0 ≤ D) (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hp : ∀ x, 0 ≤ p x) (hph : ∀ x, p x ≤ h x)
    (dom : ∀ x, W x ≤ p x * exp (A + t*y x))
    (iw : Integrable W μ) (ip : Integrable p μ)
    (ih : Integrable (fun x => h x * exp (y x)) μ)
    (prob : (∫ x, p x ∂μ) ≤ exp (-D))
    (moment : (∫ x, h x * exp (y x) ∂μ) ≤ exp T)
    (test : I / M = ∫ x, W x ∂μ)
    (tilt : A+t*T ≤ L * (w*v*B n + q / B n)) :
    I / Z ≤ exp (w*(K + J + 7*N) + L*q / B n +
      ((C/a + L)*(w*v))*B n - D/2) := by
  have ev := event ht (show t ≤ 1 by linarith) hp hph dom iw ip ih prob moment
  have ref := reference ha hc hv pos grow base step
  refine calibrated hz hm hd hu (test.le.trans ev) ?_
  rw [transfer]
  have scaled := mul_le_mul_of_nonneg_left ref hw
  rw [mul_add L, ← mul_div_assoc] at tilt
  linarith only [scaled, cover, eMono, pMono, secant, tilt]

/-- Cost of an image term with v = q N³. The factor q is the ratio
of the volume to the cube of the shortest length. -/
theorem images {N c q : ℝ} (hN : 0 ≤ N) (hc : 0 < c) (hq : 0 ≤ q) :
    q*N^3 * exp (-(c*N)) ≤ q*(3/c)^3 := by
  have h : N ≤ 3/c * exp (c*N/3) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [add_one_le_exp (c*N/3)]
  have h3 := pow_le_pow_left₀ hN h 3
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (c*N/3) = c*N by push_cast; ring] at h3
  rw [mul_assoc, Real.exp_neg, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (exp_pos _)).mpr h3) hq

end YMCS.AbsoluteMass
