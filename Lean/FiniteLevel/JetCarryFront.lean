import JetCarryBack
/-!
# Summing one-point errors forward from the exact microscopic centering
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

def Rule.front (r : Rule p) (ρ : ℝ) :=
  10*r.cap*(l.val:ℝ)^4 * YMCS.Curvature.Scales.price (exponent l ρ) 5

lemma Rule.front_pos (r : Rule p) {ρ : ℝ} (h : 0 < ρ) : 0 < r.front ρ := by
  have := exponent_pos l h
  have := r.cap_pos
  unfold Rule.front YMCS.Curvature.Scales.price
  positivity

def Front {r : Rule p} {X : Locations 2} {z : ℝ} (ρ : ℝ) (I : Laws M) (d : State r X z Y β) :=
  ∀ i, ‖I.normalizedProbe (d.φ i)‖ ≤ r.front ρ * z^3 / β

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)

lemma half_price :
    5*(r.cap * units z w.β)*exp (-(exponent l ρ*w.F)) ≤ r.front ρ * z^3 / w.F / 2 := by
  have u := w.hz
  have f := w.fp
  have c := r.cap_pos
  have y := mul_le_mul_of_nonneg_left (monomial (exponent_pos l w.pos) f.le 5)
    (show 0 ≤ 5*r.cap*(l.val:ℝ)^4*z^3 / w.F by positivity)
  rw [units_scale l z w.β]
  change 5*(r.cap * ((l.val:ℝ)^4 * units z w.F))*_ ≤ _
  refine le_trans (le_of_eq ?_) (y.trans_eq ?_)
  · unfold units
    field_simp
  unfold Rule.front
  ring

lemma front_shrink : r.front ρ * z^3 / w.β ≤ r.front ρ * z^3 / w.F / 2 := by
  have a := r.front_pos w.pos
  have u := w.hz
  have f := w.fp
  rw [div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have t : (2:ℝ) ≤ l.val := by exact_mod_cast r.block
  exact (mul_le_mul_of_nonneg_left t f.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem forward (u : w.Follows d e) (v : Front ρ w.I d) : Front ρ w.whole e := by
  intro i
  have h := (w.compare_mean d e u i).trans w.half_price
  rw [norm_sub_rev] at h
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add h ((v i).trans w.front_shrink)).trans_eq (add_halves _))

#print axioms half_price
#print axioms forward
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
