import LoopTimeRibbon
/-!
# From a single temporal ribbon to the actual scalar Wilson increment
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

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open scoped Matrix.Norms.L2Operator

lemma tick_site : Plane.join (N:=N) 0 1 = tick := by
  funext i
  fin_cases i <;> simp [Plane.join,tick]

lemma slide (U : Field N) (x : Site N) (w : List Dir) :
    (links (shiftBy 1 U)).along x w = (links U).along (x+tick) w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    have e : (links (shiftBy 1 U)).U x d = (links U).U (x+tick) d := by
      simp only [links,shiftBy,tick_site,Rigid.slide]
      split
      · change (U (x-Pi.single d.1 1+tick,d.1))⁻¹ =
          (U (x+tick-Pi.single d.1 1,d.1))⁻¹
        rw [sub_add_eq_add_sub]
      rfl
    rw [Links.along,Links.along,e,ih,add_right_comm x tick]
    rfl

theorem bound (p : 0 < r) (U : Field N) (C : Spatial N)
    (h : ∀ e ∈ flags C.point C.word, SiteCut.mark true e U < 2*r) :
    ‖(insertion C 0).fn U - (insertion C 1).fn U‖ ≤ C.word.length * Real.sqrt (4*r) := by
  let g := U (C.point,2)
  let X := C.hol U
  let Y := C.hol (shiftBy 1 U)
  have t := walk p U C.point C.word h
  rw [C.closes,← slide] at t
  change op.d (X*g) (g*Y) ≤ _ at t
  rw [← op.right g⁻¹,mul_inv_cancel_right] at t
  have a := (half_trace_diff X (g*Y*g⁻¹)).trans t
  have e : (g*Y*g⁻¹).val.trace = Y.val.trace := conjugated_trace _ _
  rw [e] at a
  rw [insertion_zero,← zero_add (1:Stamp N),← shifted_value,insertion_zero]
  exact a

def cut (r : ℝ) (S : Finset (Place N)) (U : Field N) : ℂ :=
  ∏ e ∈ S, (1 - (ramp r (SiteCut.mark true e U) : ℂ))

lemma cut_small (p : 0 < r) {S : Finset (Place N)} {U : Field N} (h : cut r S U ≠ 0) :
    ∀ e ∈ S, SiteCut.mark true e U < 2*r := by
  intro e m
  by_contra! b
  exact h (prod_eq_zero m (by rw [ramp_one p b,Complex.ofReal_one,sub_self]))

lemma cut_continuous (r : ℝ) (S : Finset (Place N)) : Continuous (cut r S) :=
  continuous_finsetProd _ fun e _ =>
    continuous_const.sub (Complex.continuous_ofReal.comp
      ((show Continuous (ramp r) from by unfold ramp; fun_prop).comp (mark_cont true e)))

end Ribbon

#print axioms Ribbon.tick_site
#print axioms Ribbon.slide
#print axioms Ribbon.bound
#print axioms Ribbon.cut_small
#print axioms Ribbon.cut_continuous

end YMCS.Torus.WilsonLoop.Time
