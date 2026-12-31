import JetSplitHistory
/-!
# Projection-free first-order odd expansion and finite-band estimate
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

variable (v : t.Readings)

theorem approximation (hz : 0 < z) :
    |s.read.im - ∑ i, (v i).total| ≤ splitCost r*z^2 + P.rough*z^3 := by
  have x := (Complex.abs_im_le_norm _).trans (h.transfer hz)
  have y := (abs_sum_le_sum_abs _ _).trans (t.cost v)
  rw [Complex.sub_im,Complex.im_sum] at x
  rw [sum_sub_distrib] at y
  rw [add_comm (splitCost r * z^2)]
  exact (abs_sub_le _ _ _).trans (add_le_add x y)

theorem variation (hz : 0 < z) :
    (∑ i, |(v i).total|) ≤ allCost r*z + splitCost r*z^2 := by
  have q := add_le_add (t.absolute hz) (t.cost v)
  rw [← sum_add_distrib] at q
  refine le_trans (sum_le_sum fun i _ => ?_) q
  simpa only [sub_sub_cancel] using
    abs_sub ((h.increment i).im) ((h.increment i).im - (v i).total)

theorem split_band (hz : 0 < z) (ha : 0 ≤ a) :
    |s.read.im - ∑ i ∈ h.window a, (v i).total| ≤
      splitCost r*z^2 + P.rough*z^3 + outsideCost r*a*z :=
  t.localize hz ha _ ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => abs_nonneg _)).trans (t.cost v))

theorem agreement (hz : 0 < z) (c : h.Charts) :
    (∑ i, |((c i).gaussianTerm + (c i).interactionTerm).im - (v i).total|) ≤
      (P.high + splitCost r)*z^2 := by
  have y := add_le_add (h.expansion c hz).2.2 (t.cost v)
  rw [← sum_add_distrib,← add_mul] at y
  refine le_trans (sum_le_sum fun i _ => ?_) y
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_sub_comm,← Complex.sub_im]
  exact Complex.abs_im_le_norm _

#print axioms approximation
#print axioms variation
#print axioms split_band
#print axioms agreement
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
