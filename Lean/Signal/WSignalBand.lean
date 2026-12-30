import WSignalIntegrate
/-!
# Explicit endpoints and lower price for a finite energy band
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
variable {c γ B : ℝ} (a : 0 < c) (e : 0 < γ) (g : 0 < B)

def fraction (γ B : ℝ) := γ/(4*B)
def bottom (γ B : ℝ) := 2*Real.log (1+fraction γ B)
def top (c γ B : ℝ) := bottom γ B + 1 + 2*|Real.log (fraction γ B)|/c
def minimum (c γ B : ℝ) := γ/(2*Real.exp (top c γ B/2))

include e g in
lemma fraction_pos : 0 < fraction γ B := div_pos e (by positivity)

include g in
lemma fraction_mul : fraction γ B * B = γ/4 := by
  unfold fraction
  field_simp

include e g in
lemma bottom_pos : 0 < bottom γ B :=
  mul_pos (by norm_num) (Real.log_pos (lt_add_of_pos_right 1 (fraction_pos e g)))

include a in
lemma top_gt : bottom γ B < top c γ B := by
  unfold top
  exact (lt_add_of_pos_right _ zero_lt_one).trans_le (le_add_of_nonneg_right (by positivity))

include e in
lemma minimum_pos : 0 < minimum c γ B := div_pos e (by positivity)

include e g in
lemma bottom_identity : Real.exp (bottom γ B / 2) = 1 + fraction γ B := by
  have x := fraction_pos e g
  rw [bottom,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_log (by positivity)]

include a e g in
lemma top_discount : Real.exp (-top c γ B * c/2) ≤ fraction γ B := by
  rw [← Real.le_log_iff_exp_le (fraction_pos e g)]
  have x : 2*|Real.log (fraction γ B)|/c ≤ top c γ B := by
    rw [top]
    exact le_add_of_nonneg_left (add_nonneg (bottom_pos e g).le zero_le_one)
  linarith only [(div_le_iff₀ a).mp x,neg_le_abs (Real.log (fraction γ B))]

#print axioms fraction_pos
#print axioms fraction_mul
#print axioms bottom_pos
#print axioms top_gt
#print axioms minimum_pos
#print axioms bottom_identity
#print axioms top_discount
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
