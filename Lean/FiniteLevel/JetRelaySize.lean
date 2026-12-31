import JetRelayMean
/-!
# Scale weights for the connected field at nonzero background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open YMCS.Curvature.Scales


namespace Rule
variable (r : Rule p) {z : ℝ}
def payMean (n : ℕ) := r.budget * powerPrice p.ε (2*(1+n))
def payPair (n : ℕ) := r.K^2 * powerPrice p.ε (2*(2+n))

def error (n : ℕ) (z x : ℝ) :=
  r.payMean n*z^n * (x^(3-n)*exp (-(r.c*x))) +
  r.payPair n*z^n * (x^(6-n)*exp (-(r.c*x)))

def integrated (n : ℕ) :=
  r.payMean n * YMCS.Curvature.Scales.reserve r.c (2-n) + r.payPair n * YMCS.Curvature.Scales.reserve r.c (5-n)

lemma mean_pos (n : ℕ) : 0 < r.payMean n :=
  mul_pos r.budget_pos (powerPrice_pos p.room.scale _)

lemma pair_pay_pos (n : ℕ) : 0 < r.payPair n :=
  mul_pos (pow_pos r.K_pos _) (powerPrice_pos p.room.scale _)

lemma err_pos (hz : 0 < z) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < r.error n z x := by
  have := r.mean_pos n
  have := r.pair_pay_pos n
  unfold error
  positivity

lemma err_sum {m : ℕ} {x : ℕ → ℝ} (t : Cascade m x) (hz : 0 < z) (n : ℕ) (hn : n ≤ 2) :
    (∑ i : Fin m, r.error n z (x i)) ≤ r.integrated n*z^n := by
  have a := mul_le_mul_of_nonneg_left (fin_scales t r.decay (2-n))
    (mul_pos (r.mean_pos n) (pow_pos hz n)).le
  have b := mul_le_mul_of_nonneg_left (fin_scales t r.decay (5-n))
    (mul_pos (r.pair_pay_pos n) (pow_pos hz n)).le
  rw [mul_sum,show 2-n+1 = 3-n by omega] at a
  rw [mul_sum,show 5-n+1 = 6-n by omega] at b
  have u := add_le_add a b
  rw [← sum_add_distrib] at u
  exact u.trans_eq (by unfold integrated; ring)

#print axioms err_sum
end Rule
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
