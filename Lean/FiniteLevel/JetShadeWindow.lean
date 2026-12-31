import JetShadeOutside
/-!
# A finite-band reduction for the actual complex input charts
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

def localSum (h : History k P z s) (v : h.Charts) (a : ℝ) :=
  ∑ i ∈ h.window a, ((v i).gaussianTerm + (v i).interactionTerm).im

include t

theorem localize (hz : 0 < z) (ha : 0 ≤ a) (f : Fin (h.n+1) → ℝ)
    (hf : (∑ i ∈ h.window a, |(h.increment i).im - f i|) ≤ b) :
    |s.read.im - ∑ i ∈ h.window a, f i| ≤ b + P.rough*z^3 + outsideCost r*a*z := by
  have x := (Complex.abs_im_le_norm _).trans (h.transfer hz)
  have y := (abs_sum_le_sum_abs _ _).trans hf
  have u := (abs_sum_le_sum_abs _ _).trans (t.discarded hz ha)
  rw [Complex.sub_im,Complex.im_sum] at x
  rw [sum_sub_distrib] at y
  rw [← sum_add_sum_compl (h.window a) (fun i => (h.increment i).im)] at x
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add y x)) u))
  congr 1
  ring

theorem band_error (hz : 0 < z) (ha : 0 ≤ a) (v : h.Charts) :
    |s.read.im - localSum h v a| ≤ P.high*z^2 + P.rough*z^3 + outsideCost r*a*z := by
  refine t.localize hz ha (fun i => ((v i).gaussianTerm + (v i).interactionTerm).im) ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
    (le_trans (sum_le_sum fun i _ => ?_) (h.expansion v hz).2.2)
  rw [← Complex.sub_im]
  exact Complex.abs_im_le_norm _

#print axioms localize
#print axioms band_error
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
