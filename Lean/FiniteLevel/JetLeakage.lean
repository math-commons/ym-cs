import JetTransport
/-!
# Summable rejection errors and the terminal law

At x = d/a at least one the polynomial cap by itself suffices.
Below one the mixed insertion must have its constant removed, leaving
a cube of x. Exponential rejection makes either charge summable in the
inverse coupling. We keep the terminal mass factor explicit.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited.Transport
open YMCS.Curvature.Scales
variable {k : ℤ} {J : ℕ} {x : ℕ → ℝ} {z c K δ U η : ℝ}
  {T : Fin J → PairStep k} {A : ∀ i, Inherited (T i)}
  {v : ∀ i, Transport (A i)} {m : ℕ}

/-- The power m is fixed but need not be small. -/
def Caps (v : ∀ i, Transport (A i)) (x : ℕ → ℝ) (U η : ℝ) (m : ℕ) :=
  ∀ i : Fin J, η ≤ (v i).rate ∧
    (x i ≤ 1 → (v i).b ≤ U * (T i).output^m * x i^3) ∧
    (1 < x i → (v i).b ≤ U * (T i).output^m)

lemma Caps.power (cap : Caps v x U η m) (hU : 0 ≤ U) (i : Fin J) :
    (v i).b ≤ U * (T i).output^m * x i^3 := by
  have f := output_pos (T i)
  rcases le_or_gt (x i) 1 with r|r
  · exact (cap i).2.1 r
  exact ((cap i).2.2 r).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ r.le))

def losses (U η : ℝ) (m : ℕ) := 5 * U * reserve η (m+2)

lemma losses_nonneg (hU : 0 ≤ U) (hη : 0 < η) (m : ℕ) : 0 ≤ losses U η m :=
  mul_nonneg (by positivity) (reserve_nonneg hη _)

theorem leakage (h : Physical T x z c K δ) (hz : 0 < z) (hU : 0 ≤ U) (hη : 0 < η)
    (cap : Caps v x U η m) :
    (∑ i, ‖(A i).incoming (v i).I - (v i).exit - ((A i).change + (T i).value)‖) ≤
      losses U η m * z^3 := by
  let y := fun j => x j / z
  have b : Cascade J y := by
    refine ⟨fun i hi => div_nonneg (h.steps.nn _ hi) hz.le,fun i hi => ?_⟩
    unfold y
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.steps.gap _ hi) hz.le
  have t := mul_le_mul_of_nonneg_left (fin_scales b hη (m+2))
    (show 0 ≤ 5*U*z^3 by positivity)
  rw [mul_sum] at t
  refine le_trans (sum_le_sum fun i _ => (v i).compare.trans ?_) (t.trans_eq ?_)
  · have f := output_pos (T i)
    have u := cap.power hU i
    have q := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (cap i).1 f.le))
    have a := mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 5))
      q (exp_pos _).le (mul_nonneg (by norm_num) ((v i).bn.trans u))
    have w : y i = (T i).output := by rw [show y i = x i / z from rfl,h.spacing,mul_div_cancel_left₀ _ hz.ne']
    refine a.trans_eq ?_
    rw [w,h.spacing i,show m+2+1=m+3 by omega,pow_add]
    ring
  · unfold losses
    ring

variable {s : PairStep k} {a : Inherited s}

def massCost (w : Transport a) := 1 + exp (massPrice s.p w.A w.C s.output s.M)

theorem terminal (w : Transport a) (hv : 0 ≤ U) (hz : 0 ≤ z)
    (p : PricedField (U*z^3) w.residual) : ‖w.exit‖ ≤ U * w.massCost * z^3 := by
  refine (p.terminal (by positivity) w.next w.pos).trans_eq ?_
  unfold massCost
  ring

#print axioms leakage
#print axioms terminal
end PairStep.Inherited.Transport
end YMCS.Marked.XJ.Match.Compatible
end
