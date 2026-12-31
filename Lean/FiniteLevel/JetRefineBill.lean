import JetRefineEstimate
/-!
# Summable edge costs for the extracted coefficients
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
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Linked YMCS.Curvature.Scales

def Rule.meanSum (r : Rule p) := r.oddBudget + 16*r.lump
def Rule.pairSum (r : Rule p) := 2*r.K*(r.oddK + 2*markMass r 16 1)

lemma Rule.mark_constant (r : Rule p) : 0 < markMass r 16 1 := by
  have := r.K_pos
  have := powerPrice_pos p.room.scale (2*(4+16))
  unfold markMass
  positivity

lemma Rule.meanSum_pos (r : Rule p) : 0 < r.meanSum := by
  have := r.oddBudget_pos
  have := r.lump_pos
  unfold meanSum
  positivity

lemma Rule.pairSum_pos (r : Rule p) : 0 < r.pairSum := by
  have := r.oddK_pos
  have := r.mark_constant
  have := r.K_pos
  unfold pairSum
  positivity

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
lemma coarse_cube : w.x^3 ≤ z^3*w.β^3 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ w.xp.le (mul_le_mul_of_nonneg_left w.mono w.hz.le) _

theorem mean_bill :
    meanBill r z w.β ≤ r.meanSum*z^3*(1/w.β) := by
  have u := r.threshold_one.trans w.start
  have b := w.prev.pos
  have k := r.oddBudget_pos
  have j := r.lump_pos
  have a := w.hz
  have e := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos r.decay w.xp).le)
  have v : w.x^3 ≤ z^3*w.β^7 :=
    w.coarse_cube.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (by decide)) (by positivity))
  have g : w.β^6 ≤ w.β^7 := pow_le_pow_right₀ u (by decide)
  unfold meanBill bondNumerator
  calc
    _ ≤ (r.oddBudget * (z^3*w.β^7) * 1 + 2*(8*r.lump*z^3*w.β^7)) / w.β^8 := by
      have := w.xp
      have q := w.odd_bond.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left v k.le) e (exp_pos _).le (by positivity))
      gcongr
    _ = _ := by unfold Rule.meanSum; field_simp; ring

theorem pair_bill :
    pairBill r z w.β ≤ r.pairSum*z^6*(1/w.β) := by
  have u := r.threshold_one.trans w.start
  have b := w.prev.pos
  have g := r.K_pos
  have t := w.hz
  have d := r.oddK_pos
  have y := w.xp
  have a := w.coarse_cube
  have c := r.mark_constant
  have h : 0 < markMass r 16 z := by
    have := powerPrice_pos p.room.scale (2*(4+16))
    unfold markMass
    positivity
  have j : weight (r.leaf z w.β) ≤ r.K * (w.β * (z^3*w.β^3)) := by
    refine (r.leaf_size w.hz w.floor).trans ?_
    change r.K * (w.F * w.x^3) ≤ _
    gcongr
    exact w.mono
  have k : markMass r 16 z ≤ markMass r 16 1 * (z^3*w.β^3) := by
    have e : markMass r 16 z = markMass r 16 1 * z^3 := by unfold markMass; ring
    rw [e,← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ u)
  unfold pairBill
  rw [w.odd_leaf]
  calc
    _ ≤ 2*(r.K*(w.β*(z^3*w.β^3))) *
        ((r.oddK*(z^3*w.β^3) + 2*(markMass r 16 1*(z^3*w.β^3))) / w.β^8) := by
      have := weight_pos (r.leaf_pos w.hz w.start)
      gcongr
    _ = _ := by unfold Rule.pairSum; field_simp

#print axioms mean_bill
#print axioms pair_bill

end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
