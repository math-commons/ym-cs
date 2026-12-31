import JetRefineScales
/-!
# A symmetric probe for the quadratic response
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

namespace Probe
def second (f : ℝ → ℂ) (h : ℝ) := (f h + f (-h) - 2 * f 0) / (2*(h:ℂ)^2)

variable {h δ : ℝ} {f g : ℝ → ℂ}
lemma second_sub : second f h - second g h = second (fun x => f x - g x) h := by
  unfold second
  rw [← sub_div]
  ring

lemma second_bound (live : 0 < h) (small : h ≤ 1)
    (b : ∀ t, |t| ≤ 1 → ‖f t‖ ≤ δ) : ‖second f h‖ ≤ 2*δ / h^2 := by
  have a := (abs_of_pos live).trans_le small
  have q := (norm_sub_le (f h + f (-h)) (2 * f 0)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (b h a) (b (-h) (by rwa [abs_neg]))))
      ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (b 0 (by simp)) (norm_nonneg _))))
  rw [show ‖(2:ℂ)‖ = 2 by norm_num] at q
  rw [second,norm_div,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos live]
  calc
    _ ≤ (δ+δ+2*δ)/(2*h^2) := div_le_div_of_nonneg_right q (by positivity)
    _ = _ := by ring

theorem stability (live : 0 < h) (small : h ≤ 1)
    (b : ∀ t, |t| ≤ 1 → ‖f t - g t‖ ≤ δ) :
    ‖second f h - second g h‖ ≤ 2*δ / h^2 := by
  rw [second_sub]
  exact second_bound live small b

lemma cost {B w C : ℝ} (live : 0 < B) (n : ℕ) :
    w * (1/B^n)^2 + 2*(C/B^(4*n)) / (1/B^n)^2 = (w + 2*C) / B^(2*n) := by
  rw [mul_comm 4 n,mul_comm 2 n,pow_mul,pow_mul]
  field_simp

#print axioms stability
#print axioms cost
end Probe
end YMCS.Marked.XJ.Match.Compatible
end
