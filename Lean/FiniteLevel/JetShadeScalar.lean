import JetShadeGrow
/-!
# The two odd scalar increments at their natural powers of the separation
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
lemma pair_scalar :
    (w.step d).directCost (r.leaf z w.β) (r.oddLeaf z w.β) ≤
      r.direct * z * (w.x^5 * exp (-(r.c*w.x))) := by
  have t : weight (r.leaf z w.β) ≤ r.K * (w.F*w.x^3) := w.leaf_price d 0
  have f := w.fp
  have e := w.xp
  have k := r.K_pos
  have g := r.oddK_pos
  have m := powerPrice_pos p.room.scale 6
  have y := powerPrice_pos p.room.scale 4
  have b := weight_pos (r.leaf_pos w.hz w.start)
  have i := (w.decay_pair d).trans w.decay_double
  rw [PairStep.directCost,w.odd_leaf]
  change weight (r.leaf z w.β)^2 * exp (-(w.step d).separation) *
    (powerPrice p.ε 6 / w.F^3) + 2 * (weight (r.leaf z w.β) * (r.oddK * w.x^3) *
    exp (-(w.step d).separation) * (powerPrice p.ε 4 / w.F^2)) ≤ _
  calc
    _ ≤ (r.K * (w.F*w.x^3))^2 * exp (-(r.c*w.x)) *
        (powerPrice p.ε 6 / w.F^3) + 2 * (r.K * (w.F*w.x^3) * (r.oddK * w.x^3) *
        exp (-(r.c*w.x)) * (powerPrice p.ε 4 / w.F^2)) := by gcongr
    _ = _ := by unfold Rule.direct x; field_simp

lemma shift_scalar :
    (w.step d).passedCost (r.bond z w.β) (r.oddBond z w.β) ≤
      r.passed * z * (w.x^2 * exp (-(r.c*w.x))) := by
  have t : weight (r.bond z w.β) ≤ r.budget * (w.F*w.x^3) * exp (-(2*r.c*w.x)) :=
    w.bond_price d
  have f := w.fp
  have e := w.xp
  have k := r.budget_pos
  have m := powerPrice_pos p.room.scale 2
  have y := powerPrice_pos p.room.scale 4
  have i := w.decay_double
  have g := w.odd_bond
  change weight (r.bond z w.β) * (powerPrice p.ε 4 / w.F^2) +
    weight (r.oddBond z w.β) * (powerPrice p.ε 2 / w.F) ≤ _
  calc
    _ ≤ r.budget * (w.F*w.x^3) * exp (-(2*r.c*w.x)) * (powerPrice p.ε 4 / w.F^2) +
        r.oddBudget * w.x^3 * exp (-(r.c*w.x)) * (powerPrice p.ε 2 / w.F) := by gcongr
    _ ≤ r.budget * (w.F*w.x^3) * exp (-(r.c*w.x)) * (powerPrice p.ε 4 / w.F^2) +
        r.oddBudget * w.x^3 * exp (-(r.c*w.x)) * (powerPrice p.ε 2 / w.F) := by gcongr
    _ = _ := by unfold Rule.passed x; field_simp

theorem odd_increment (h : OddState d) :
    |(w.increment d).im| ≤ r.passed*z*(w.x^2*exp (-(r.c*w.x))) +
      r.direct*z*(w.x^5*exp (-(r.c*w.x))) := by
  rw [increment,Complex.add_im]
  exact (abs_add_le _ _).trans (add_le_add ((w.single d h).trans (w.shift_scalar d))
    ((w.pair d h).2.trans (w.pair_scalar d)))

#print axioms odd_increment
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
