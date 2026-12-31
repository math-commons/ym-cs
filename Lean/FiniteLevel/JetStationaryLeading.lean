import JetStationarySum
import JetStationaryGaussian
/-!
# The leading field from stationary clover marks and Gaussian tangent covariances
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
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

def tangentCost (r : Rule p) := 2 * (r.payPair 0 * reserve r.c 5)

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
variable (v : t.Readings)
def leading (i : Fin (h.n+1)) :=
  (v i).realPair.directAt 4 (y.point i).val

lemma leading_re (i : Fin (h.n+1)) : (y.leading v i).im = 0 :=
  (t.tests i).ref.even_direct (v i).realPair (y.point i).property

lemma leading_eq (i : Fin (h.n+1)) :
    y.leading v i = (((t.edge i).w.step (t.edge i).d).weight:ℂ) *
      (v i).realPair.tangentCovariance (y.point i).val := by
  have p := (v i).realPair.gaussian_background (u:=(y.point i).val) (y.point i).property
  rw [(v i).realPair.passed_below,zero_add] at p
  exact p

lemma difference (i : Fin (h.n+1)) :
    ‖y.realSource i - y.leading v i‖ ≤
      2 * (r.payPair 0 * (h.x i^6*exp (-(r.c*h.x i)))) := by
  have q := (t.edge i).w.pair_pay (t.edge i).d 0 (by decide)
  rw [pow_zero,mul_one] at q
  have a := (t.tests i).ref.at_point (v i).realPair (x:=(y.point i).val) (y.point i).property
  have b := (t.tests i).ref.at_identity
  rw [realSource,source,sub_right_comm,t.ratio_eq,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (a.trans q) (b.trans q))

theorem gaussian_replacement (v : t.Readings) :
    (∑ i ∈ prefixSet (h.n+1) m, ‖y.realSource i - y.leading v i‖) ≤ tangentCost r := by
  have u := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 5)
    (r.pair_pay_pos 0).le
  have a := mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum,mul_sum] at a
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans
    ((sum_le_sum fun i _ => y.difference v i).trans a)

theorem leading_error (hm : m ≤ h.n+1) (empty : t.Empty) :
    ‖y.bond m - ∑ i ∈ prefixSet (h.n+1) m, y.leading v i‖ ≤
      2*r.oddBond z (t.frame m).scale + tangentCost r := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (y.reference_error hm empty) ?_)
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (y.gaussian_replacement v)

#print axioms leading_eq
#print axioms gaussian_replacement
#print axioms leading_error
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
