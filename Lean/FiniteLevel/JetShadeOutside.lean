import JetShadeScale
/-!
# Uniform localization of the imaginary part without a projection hypothesis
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

def outsideCost (r : Rule p) :=
  r.passed * outsidePrice r.c 0 + r.direct * outsidePrice r.c 3

def allCost (r : Rule p) :=
  r.passed * reserve r.c 1 + r.direct * reserve r.c 4

include t

theorem discarded (hz : 0 < z) (ha : 0 ≤ a) :
    (∑ i ∈ (h.window a)ᶜ, |(h.increment i).im|) ≤ outsideCost r*a*z := by
  have m := mul_le_mul_of_nonneg_left (outside h.physical.steps r.decay ha 0)
    (mul_pos r.passed_pos hz).le
  have n := mul_le_mul_of_nonneg_left (outside h.physical.steps r.decay ha 3)
    (mul_pos r.direct_pos hz).le
  rw [mul_sum] at m n
  have u := add_le_add m n
  rw [← sum_add_distrib] at u
  exact (sum_le_sum fun i _ => t.increment i).trans (u.trans_eq (by unfold outsideCost; ring))

theorem absolute (hz : 0 < z) :
    (∑ i, |(h.increment i).im|) ≤ allCost r*z := by
  have m := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 1)
    (mul_pos r.passed_pos hz).le
  have n := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 4)
    (mul_pos r.direct_pos hz).le
  rw [mul_sum] at m n
  have u := add_le_add m n
  rw [← sum_add_distrib] at u
  exact (sum_le_sum fun i _ => t.increment i).trans (u.trans_eq (by unfold allCost; ring))

theorem sample (hz : 0 < z) :
    |s.read.im| ≤ allCost r*z + P.rough*z^3 := by
  have b := (Complex.abs_im_le_norm _).trans (h.transfer hz)
  rw [Complex.sub_im,Complex.im_sum] at b
  have x := (abs_sum_le_sum_abs _ _).trans (t.absolute hz)
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp b).1,(abs_le.mp x).1],
    by linarith [(abs_le.mp b).2,(abs_le.mp x).2]⟩)

#print axioms discarded
#print axioms absolute
#print axioms sample
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
