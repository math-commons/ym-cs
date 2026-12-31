import JetLagCost
/-!
# Discard distant scales and truncate the explicit incoming sources at the same time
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

variable {n : ℕ} (q : t.Readings) (c : t.Expansions) (v : t.Views n)

/-- Used only where all n previous steps exist. -/
def limitedAt (i : Fin (h.n+1)) :=
  if e : n ≤ i.val then t.sampledMain q i + t.residual q i + t.shortProbe i e q c v else 0

def additional (i : Fin (h.n+1)) :=
  2*excess (r:=r) (h:=h) i + 2*probeCost r*z^3*(1/(t.frame (i.val+1)).scale)

theorem additional_sum :
    ∑ i, t.additional i ≤ 2*splitCost r*z^2 + 4*probeCost r*z^3 := by
  have u := t.inverse_sum (m:=h.n+1) le_rfl
  rw [show prefixSet (h.n+1) (h.n+1) = univ by ext i; simp [in_prefix]; omega] at u
  have b := t.one_at (m:=h.n+1) le_rfl
  have a := (one_div_le_one_div_of_le one_pos b).trans_eq (div_one _)
  have g := u.trans (mul_le_mul_of_nonneg_left a (by norm_num))
  have d := mul_le_mul_of_nonneg_left g
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (probe_pos r)) (pow_pos t.positive 3)).le
  unfold additional
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (excess_sum (r:=r) (h:=h))
    (by norm_num : (0:ℝ) ≤ 2)) d).trans_eq (by ring)

lemma additional_nn (i : Fin (h.n+1)) : 0 ≤ t.additional i := by
  have a := r.meanPrice_pos
  have b := r.pairPrice_pos
  have d := t.xpos i
  have u := probe_pos r
  have w := t.positive
  have y := one_pos.trans_le (t.one_at i.isLt)
  unfold additional excess
  positivity

theorem limited_window (ha : 0 ≤ a) (small : z ≤ 1) (start : ∀ i ∈ h.window a, n ≤ i.val) :
    |s.read.im - ∑ i ∈ h.window a, t.limitedAt q c v i| ≤
      4*splitCost r*z^2 + (P.rough+1+4*probeCost r)*z^3 +
        (outsideCost r*a + allCost r*factor l n)*z := by
  have d : ∑ i ∈ h.window a, |t.trimmed q n i - t.limitedAt q c v i| ≤
      2*splitCost r*z^2 + 4*probeCost r*z^3 := by
    refine (sum_le_sum fun i b => ?_).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => t.additional_nn i)).trans
        t.additional_sum)
    rw [limitedAt,dif_pos (start i b),trimmed,add_sub_add_left_eq_sub]
    exact t.recent_cost i (start i b) q c v small
  have k := (abs_sum_le_sum_abs _ _).trans d
  rw [sum_sub_distrib] at k
  exact (abs_sub_le _ _ _).trans ((add_le_add (t.trimmed_window q n ha) k).trans_eq (by ring))

#print axioms additional_sum
#print axioms limited_window
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
