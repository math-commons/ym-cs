import JetShadeSizes
/-!
# The extra inverse power is contracted by the stationary pullback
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
lemma cube_scale : (z*w.β)^3 = (l.val:ℝ)^3*w.x^3 := by
  unfold x F
  field_simp

lemma discount (v : ℝ) (hv : 0 ≤ v) :
    v*(z*w.β)^3/(l.val:ℝ)^4 ≤ v/2*w.x^3 := by
  have t : (2:ℝ) ≤ l.val := by exact_mod_cast r.block
  have := w.xp
  rw [w.cube_scale]
  calc
    _ = v/l.val*w.x^3 := by field_simp
    _ ≤ _ := by gcongr

lemma decay_step :
    exp (-(r.c*(z*w.β))) ≤ exp (-(r.c*w.x)) :=
  exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left w.mono w.hz.le) r.decay.le))

lemma decay_double : exp (-(2*r.c*w.x)) ≤ exp (-(r.c*w.x)) := by
  have := r.decay
  have := w.xp
  gcongr
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

lemma decay_pair : exp (-(w.step d).separation) ≤ exp (-(2*r.c*w.x)) := by
  have t : 3*r.c*w.x ≤ (w.step d).separation := w.gap
  have := r.decay
  have := w.xp
  exact exp_le_exp.mpr (neg_le_neg (le_trans (by gcongr; norm_num) t))

lemma odd_leaf : weight (r.oddLeaf z w.β) = r.oddK * w.x^3 := by
  rw [weight,Rule.oddLeaf,w.cube_scale,Rule.oddK]
  ring

lemma odd_bond : weight (r.oddBond z w.β) ≤ r.oddBudget * w.x^3 * exp (-(r.c*w.x)) := by
  have := r.oddH_pos
  have := w.xp
  rw [weight,Rule.oddBond,w.cube_scale,Rule.oddBudget]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left w.decay_step (by positivity))
  ring

lemma old_bond : r.oddBond z w.β/(l.val:ℝ)^4 ≤ r.oddH/2*w.x^3*exp (-(r.c*w.x)) := by
  have := r.oddH_pos
  have := w.xp
  rw [Rule.oddBond,mul_div_right_comm]
  exact mul_le_mul (w.discount _ r.oddH_pos.le) w.decay_step (exp_pos _).le (by positivity)

#print axioms discount
#print axioms old_bond
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
