import JetRefineMoment
/-!
# Keeping three powers of the running parameter in every prefix tail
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
def lump := r.payMean 16 + r.payPair 16
lemma lump_pos : 0 < r.lump := add_pos (r.mean_pos _) (r.pair_pay_pos _)

lemma major_small (hz : 0 < z) (small : z ≤ 1) (h : 1 ≤ B) :
    r.major 16 (z*B) / B^16 ≤ r.lump * z^3 / B^10 := by
  have b := one_pos.trans_le h
  have m := r.mean_pos 16
  have a := r.pair_pay_pos 16
  have e := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos r.decay (mul_pos hz b)).le)
  have k := pow_le_pow_of_le_one hz.le small (show 3 ≤ (6:ℕ) by decide)
  have d : B^3 ≤ B^6 := pow_le_pow_right₀ h (by decide)
  rw [major,mul_pow,mul_pow]
  calc
    _ ≤ (r.payMean 16*(z^3*B^6*1) + r.payPair 16*(z^3*B^6*1)) / B^16 := by gcongr
    _ = _ := by rw [lump]; field_simp

#print axioms major_small
end Rule
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
