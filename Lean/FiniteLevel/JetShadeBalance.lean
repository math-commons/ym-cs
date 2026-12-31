import JetShadeSource
/-!
# The imaginary part of a single mark and of a passed connected pair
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
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
lemma leaf_sum :
    r.oddLeaf z w.β/(l.val:ℝ)^4 + r.B*(w.step d).fee ((w.step d).w 0) ≤
      r.oddLeaf z w.F := by
  have h := w.discount _ r.oddD_pos.le
  have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w.leaf_price d 0)
    (div_nonneg (correction_pos p).le w.fp.le)) r.pos.le
  refine (add_le_add h t).trans_eq ?_
  change r.oddD/2*w.x^3 + r.B*(r.K * (w.F*w.x^3)*(correctionPrice p / w.F)) =
    r.oddD*w.x^3
  have := w.fp
  unfold Rule.oddD
  field_simp
  ring

lemma reduced_fee :
    (w.step d).fee ((w.old d).w 0) ≤ r.budget * correctionPrice p * w.x^3 * exp (-(r.c*w.x)) := by
  have := w.fp
  have := w.xp
  have := correction_pos p
  have := r.budget_pos
  have m : (w.old d).w 0 ≤ r.budget * (w.F*w.x^3) * exp (-(2*r.c*w.x)) := w.bond_price d
  change (w.old d).w 0 * (correctionPrice p / w.F) ≤ _
  calc
    _ ≤ r.budget * (w.F*w.x^3) * exp (-(r.c*w.x)) * (correctionPrice p / w.F) :=
      mul_le_mul_of_nonneg_right (m.trans (mul_le_mul_of_nonneg_left w.decay_double
        (by positivity))) (by positivity)
    _ = _ := by field_simp

lemma bond_sum :
    r.oddBond z w.β/(l.val:ℝ)^4 + r.B*(w.step d).fee ((w.old d).w 0) + r.B*w.shadow ≤
      r.oddBond z w.F := by
  refine (add_le_add (add_le_add w.old_bond
    (mul_le_mul_of_nonneg_left (w.reduced_fee d) r.pos.le)) le_rfl).trans_eq ?_
  change _ = r.oddH*w.x^3*exp (-(r.c*w.x))
  unfold Rule.oddH shadow
  ring

#print axioms leaf_sum
#print axioms bond_sum
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
