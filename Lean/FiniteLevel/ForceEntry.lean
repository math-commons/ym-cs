import PulseGaussian
/-!
# Energy controls every color component of the local force
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

lemma entry_square (A : SU) :
    (A.val 0 0).im^2 ≤ 2 * (1-half A) := by
  have a := pow_le_pow_left₀ (norm_nonneg _) (entry_le A.property 0 0) 2
  rw [Complex.sq_norm,Complex.normSq_apply] at a
  have h : half A = (A.val 0 0).re := by
    simp [half,trace_fin_two,(quaternion A).1]
  rw [h]
  nlinarith only [a,sq_nonneg ((A.val 0 0).re - 1)]

lemma spot_zero (d : NoSelf N) (x : Base N) (b : Sample N) (i : Plane.Edge N) :
    Charge.spot e x 0 b 0 i = ((1-mark true (slot e i) b.1:ℝ) : ℂ) := by
  rw [Charge.spot,deformed_zero x i (d i),tag,sub_sub_cancel]
  rfl

lemma flux_square (d : NoSelf N) (x : Base N) (b : Sample N) (i : Plane.Edge N) :
    (flux e x i b)^2 ≤ 2 * mark true (slot e i) b.1 := by
  have u := congrArg Complex.re (spot_zero e d x b i)
  simp only [Charge.spot,deformed,Charge.frame,follow_zero,flux] at u ⊢
  by_cases h : src i = x
  · simp only [if_pos h,shifted_zero,Complex.ofReal_re] at u ⊢
    apply (entry_square _).trans
    linarith only [u]
  by_cases r : dst i = x
  · simp only [if_neg h,if_pos r,neg_zero,shifted_zero,Complex.ofReal_re,neg_sq] at u ⊢
    apply (entry_square _).trans
    linarith only [u]
  simp only [if_neg h,if_neg r]
  linarith only [mark_nn true (slot e i) b.1]

lemma tag_le (U : Field N) (i : Plane.Edge N) : mark true (slot e i) U ≤ 2 := by
  rw [tag]
  linarith only [(abs_le.mp (half_bound (ordinary i (Plane.line e U 0)
    (Plane.links e U 0) (Plane.links e U (finRotate _ 0))))).1]

#print axioms entry_square
#print axioms spot_zero
#print axioms flux_square
#print axioms tag_le

end Pulse
end YMCS.Torus.WilsonLoop.Time
