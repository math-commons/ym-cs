import PulseDamp
/-!
# Oriented plaquette contribution to the gauge force at one temporal link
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

lemma shifted_im (t : ℝ) (A : SU) :
    (shiftedHalf t A).im = Real.sinh t * (A.val 0 0).im := by
  rw [shiftedHalf,← Complex.ofReal_neg,← Complex.ofReal_exp,← Complex.ofReal_exp]
  simp [(quaternion A).1,Real.sinh_eq,div_eq_mul_inv,-Complex.ofReal_exp]
  ring

variable (x : Base N) (i : Plane.Edge N)
def flux (b : Sample N) :=
  let h := b.2 x
  let s := stream e b 0 (src i)
  let y := stream e b 0 (dst i)
  let A := source e b 0 i
  let B := source e b (finRotate _ 0) i
  if src i = x then ((Charge.front h s y A B).val 0 0).im
  else if dst i = x then -((Charge.back h s y A B).val 0 0).im
  else 0

lemma spot_im (b : Sample N) (t : ℝ) :
    (Charge.spot e x t b 0 i).im = Real.sinh t * flux e x i b := by
  simp only [Charge.spot,deformed,Charge.frame,follow_zero,flux]
  split
  · rw [shifted_im]
  split
  · rw [← Complex.ofReal_neg,shifted_im,Real.sinh_neg,neg_mul,mul_neg]
  simp

lemma flux_cont : Continuous (flux e x i) := by
  have h := deformed_sep x i (h:=fun b => frame e b 0) (v:=fun b => stream e b 0)
    (A:=fun b => source e b 0) (B:=fun b => source e b (finRotate _ 0))
    ((continuous_apply 0).comp (frame_cont e)) ((continuous_apply 0).comp (stream_cont e))
    ((continuous_apply 0).comp (source_cont e))
    ((continuous_apply (finRotate _ 0)).comp (source_cont e))
  have y : flux e x i = fun b => (Charge.spot e x (1:ℝ) b 0 i).im / Real.sinh 1 := by
    funext b
    rw [spot_im,mul_div_cancel_left₀ _ (Real.sinh_pos_iff.mpr zero_lt_one).ne']
  rw [y]
  exact (Complex.continuous_im.comp (h.cont _)).div_const _

lemma flux_support (a : Line N) {U V : Field N} (w : Facet.agree (slot e i) U V) :
    flux e x i (U,a) = flux e x i (V,a) := by
  obtain ⟨r,s,t,u⟩ := support e w
  simp only [flux,stream,source,r,s,t,u]

#print axioms shifted_im
#print axioms spot_im
#print axioms flux_cont
#print axioms flux_support

end Pulse
end YMCS.Torus.WilsonLoop.Time
