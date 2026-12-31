import JetLagConditional
import ParityProfileHistory
/-!
# Uniform control after trimming the incoming signed responses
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
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow

variable (q : t.Readings) (n : ℕ)

theorem incoming_cost :
    (∑ i, |(q i).incoming - t.retained i n|) ≤
      splitCost r * z^2 + factor l n * (allCost r*z) := by
  have m := mul_le_mul_of_nonneg_left t.bill_sum (factor_pos l n).le
  rw [mul_sum] at m
  have d := add_le_add (excess_sum (r:=r) (h:=h)) m
  rw [← sum_add_distrib] at d
  refine le_trans (sum_le_sum fun i _ => ?_) d
  have a := (t.tests i).raw_error (q i)
  rw [abs_sub_comm] at a
  exact (abs_sub_le _ _ _).trans (add_le_add (a.trans (t.excess_at i)) (t.retain_error i n))

def trimmed (i : Fin (h.n+1)) := t.sampledMain q i + t.residual q i + t.retained i n

theorem trimmed_cost :
    ∑ i, |(h.increment i).im - t.trimmed q n i| ≤
    2*splitCost r*z^2 + z^3 + factor l n * (allCost r*z) := by
  have u := add_le_add (t.cost q) (add_le_add (t.measured_total q) (t.incoming_cost q n))
  rw [← sum_add_distrib,← sum_add_distrib] at u
  refine le_trans (sum_le_sum fun i _ => ?_) (u.trans_eq (by ring))
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  change |(q i).total - _| ≤ |t.sampledMain q i - t.main q i| + _
  have ms : (q i).density = t.main q i + t.residual q i := Flow.density_split (t.chart q i) (q i)
  rw [abs_sub_comm (t.sampledMain q i),Split.Terms.total,ms,trimmed,
    add_sub_add_comm,add_sub_add_right_eq_sub]
  exact abs_add_le _ _

theorem trimmed_window (ha : 0 ≤ a) :
    |s.read.im - ∑ i ∈ h.window a, t.trimmed q n i| ≤
      2*splitCost r*z^2 + (P.rough+1)*z^3 +
        (outsideCost r*a + allCost r*factor l n)*z := by
  exact (t.localize t.positive ha _ ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => abs_nonneg _)).trans (t.trimmed_cost q n))).trans_eq (by ring)

#print axioms incoming_cost
#print axioms trimmed_cost
#print axioms trimmed_window
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
