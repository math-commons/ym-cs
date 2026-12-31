import JetStationaryLeading
/-!
# Arbitrary-order background estimates in powers of the inverse coupling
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
open YMCS.Curvature.Scales
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
lemma high_mean (n : ℕ) :
    (w.old d).w 0 * (powerPrice p.ε (2*(1+n)) / w.F^(1+n)) ≤
      r.payMean n*(w.x^3*exp (-(r.c*w.x))) / w.F^n := by
  have f := w.fp
  have k := r.budget_pos
  have t := w.xp
  have g := powerPrice_pos p.room.scale (2*(1+n))
  have a : (w.old d).w 0 ≤ r.budget * (w.F*w.x^3) * exp (-(r.c*w.x)) :=
    (w.bond_price d).trans (mul_le_mul_of_nonneg_left w.decay_double (by
      change 0 ≤ r.budget * (w.F*w.x^3)
      positivity))
  refine (mul_le_mul_of_nonneg_right a (by positivity :
    0 ≤ powerPrice p.ε (2*(1+n)) / w.F^(1+n))).trans_eq ?_
  rw [Rule.payMean,pow_add,pow_one]
  field_simp

lemma high_pair (n : ℕ) :
    (w.step d).weight * exp (-(w.step d).separation) *
      (powerPrice p.ε (2*(2+n)) / w.F^(2+n)) ≤
      r.payPair n*(w.x^6*exp (-(r.c*w.x))) / w.F^n := by
  have f := w.fp
  have k := r.K_pos
  have t := w.xp
  have g := powerPrice_pos p.room.scale (2*(2+n))
  have i := (w.decay_pair d).trans w.decay_double
  have a (j) : (w.step d).w j ≤ r.K * (w.F*w.x^3) := w.leaf_price d j
  have h := (w.step d).wp 1
  unfold PairStep.weight
  calc
    _ ≤ (r.K * (w.F*w.x^3)) * (r.K * (w.F*w.x^3)) * exp (-(r.c*w.x)) *
        (powerPrice p.ε (2*(2+n)) / w.F^(2+n)) := by gcongr <;> apply a
    _ = _ := by
      rw [Rule.payPair,pow_add]
      field_simp

theorem high_mark (j : Fin 2) (n : ℕ) :
    (w.step d).w j * (powerPrice p.ε (2*(4+n)) / w.F^(4+n)) ≤
      r.K * powerPrice p.ε (2*(4+n)) * z^3 / w.F^n := by
  have f := w.fp
  have t := powerPrice_pos p.room.scale (2*(4+n))
  refine (mul_le_mul_of_nonneg_right (w.leaf_price d j)
    (by positivity : 0 ≤ powerPrice p.ε (2*(4+n)) / w.F^(4+n))).trans_eq ?_
  rw [units,pow_add]
  field_simp

#print axioms high_mean
#print axioms high_pair
#print axioms high_mark
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
