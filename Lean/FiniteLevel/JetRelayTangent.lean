import JetRelayDrift
import JetRelayGaussian
/-!
# The leading connected field is built out of Gaussian tangent covariances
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

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
def gaussianTerm (v : t.Expansions) (i : Fin (h.n+1)) :=
  (((t.edge i).w.step (t.edge i).d).weight:ℂ) * (v i).tangentCovariance (y.point i).val

lemma zero_order (v : t.Expansions) (i : Fin (h.n+1)) :
    y.term v 0 i = y.gaussianTerm v i := by
  have a : (v i).directAt 4 0 = 0 := ((v i).direct_origin 4).trans (v i).prefixes.1.1
  change ((v i).passedAt 2 (y.point i).val + (v i).directAt 4 (y.point i).val) -
    ((v i).passedAt 2 0 + (v i).directAt 4 0) = _
  rw [(v i).passed_below 0,a,zero_add,sub_zero]
  exact (v i).gaussian_background (y.point i).property

theorem principal (hm : m ≤ h.n+1) (v : t.Expansions)
    (empty : (t.frame 0).state.ψ = (fun _ => 0)) :
    ‖y.bond m - ∑ i ∈ prefixSet (h.n+1) m, y.gaussianTerm v i‖ ≤ 2*r.integrated 0 := by
  simpa only [y.zero_order,pow_zero,mul_one] using y.generated hm v 0 (by decide) empty

/-- Absolute discrepancy between two consecutive truncations,
summed before taking any real or imaginary parts. -/
theorem band_size (v : t.Expansions) (j : ℕ) (hj : j+1 ≤ 2) :
    (∑ i ∈ prefixSet (h.n+1) m, ‖y.term v (j+1) i - y.term v j i‖) ≤
      2*(r.integrated (j+1)*z^(j+1) + r.integrated j*z^j) := by
  have p := t.positive
  have bound := mul_le_mul_of_nonneg_left (add_le_add
    (r.err_sum h.physical.steps p (j+1) hj) (r.err_sum h.physical.steps p j (by omega)))
    (by norm_num : (0:ℝ) ≤ 2)
  rw [← sum_add_distrib,mul_sum] at bound
  refine le_trans (sum_le_sum fun i hi => ?_) ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => mul_nonneg (by norm_num)
      (add_nonneg (r.err_pos p (t.xpos i) _).le (r.err_pos p (t.xpos i) _).le))).trans bound)
  have e := (in_prefix i).mp hi
  rw [mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (y.bond (i.val+1)-y.bond i) _).trans ?_
  rw [norm_sub_rev (y.term _ _ _)]
  exact add_le_add (y.step v (j+1) hj i e) (y.step v j (by omega) i e)

#print axioms principal
#print axioms band_size
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
