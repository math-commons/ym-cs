import JetShadeFactor
/-!
# The imaginary part of the newly connected field fits the cubic budget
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
lemma new_odd :
    (w.step d).shadowCost (r.leaf z w.β) (r.oddLeaf z w.β) ≤
      r.background * (w.x^6 * exp (-(2*r.c*w.x))) := by
  have t : weight (r.leaf z w.β) ≤ r.K * (w.F*w.x^3) := w.leaf_price d 0
  have f := w.fp
  have e := w.xp
  have k := r.K_pos
  have g := r.oddK_pos
  have m := correction_pos p
  have y := powerPrice_pos p.room.scale 4
  have b := weight_pos (r.leaf_pos w.hz w.start)
  have i := w.decay_pair d
  rw [PairStep.shadowCost,w.odd_leaf]
  change weight (r.leaf z w.β)^2 * (exp (3*p.s₂.r) * (exp (-(w.step d).separation) *
    (powerPrice p.ε 4 / w.F^2))) + 2 * (weight (r.leaf z w.β) * (r.oddK * w.x^3) *
    (4 * exp (-(w.step d).separation) * (correctionPrice p / w.F))) ≤ _
  calc
    _ ≤ (r.K * (w.F*w.x^3))^2 * (exp (3*p.s₂.r) * (exp (-(2*r.c*w.x)) *
        (powerPrice p.ε 4 / w.F^2))) + 2 * (r.K * (w.F*w.x^3) * (r.oddK * w.x^3) *
        (4 * exp (-(2*r.c*w.x)) * (correctionPrice p / w.F))) := by gcongr
    _ = _ := by unfold Rule.background; field_simp

def shadow := r.background * YMCS.Curvature.Scales.price r.c 3 * w.x^3 * exp (-(r.c*w.x))

lemma shadow_pos : 0 < w.shadow := by
  have := r.background_pos
  have := r.decay
  have := w.xp
  unfold shadow YMCS.Curvature.Scales.price
  positivity

lemma shadow_bound :
    (w.step d).shadowCost (r.leaf z w.β) (r.oddLeaf z w.β) ≤ w.shadow := by
  have := w.xp
  have h := mul_le_mul_of_nonneg_left (monomial r.decay w.xp.le 3) r.background_pos.le
  have e := mul_le_mul_of_nonneg_right h
    (show 0 ≤ w.x^3*exp (-(r.c*w.x)) by positivity)
  refine (w.new_odd d).trans (le_trans (le_of_eq ?_) (e.trans_eq ?_))
  · rw [show -(2*r.c*w.x) = -(r.c*w.x) + -(r.c*w.x) by ring,exp_add]
    ring
  unfold shadow
  ring

#print axioms new_odd
#print axioms shadow_bound
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
