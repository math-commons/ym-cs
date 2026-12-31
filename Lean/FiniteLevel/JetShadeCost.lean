import JetShadeMarked
/-!
# Background and scalar costs before polarization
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

namespace PairStep
open Carry
variable {k : ℤ} (s : PairStep k)

open YMCS.Curvature.Scales
variable {f g : Field (Cells.fine s.l s.M) → ℂ} {b c : ℝ}
def noPhase (f : Field (Cells.fine s.l s.M) → ℂ) :=
  ∀ U V, (f U).im = (f V).im

lemma shift_eq (u : s.TestField 0 f b) : (s.carryOne u).change = s.shiftAt f := by
  rw [Inherited.change,rest_at_one,Inherited.mean,Continuation.exp_zero]
  rfl

lemma shift_bill (u : s.TestField 0 f b) :
    ‖s.shiftAt f‖ ≤ Carry.weight b * (powerPrice s.p.ε 2 / s.output) ∧
    (s.noPhase f → |(s.shiftAt f).im| ≤ Carry.weight b * (powerPrice s.p.ε 4 / s.output^2)) := by
  obtain ⟨h⟩ := (s.carryOne u).has_rows
  have p := h.mean_value
  have q := h.mean_imag
  rw [s.shift_eq u,show (2:ℕ) = 2*1 by decide,s.order_cost 1,pow_one] at p
  refine ⟨p,fun e => ?_⟩
  have w := q (fun _ => e)
  rw [s.shift_eq u,show (4:ℕ) = 2*2 by decide,s.order_cost 2] at w
  exact w

lemma cross_bill (u : s.TestField 0 f b) (v : s.TestField 1 g c) :
    Rated s.p s.home (s.cross f g)
      (Carry.weight b * Carry.weight c * (4*exp (-s.separation)*(correctionPrice s.p/s.output))) ∧
    ‖s.cross f g 1‖ ≤ Carry.weight b * Carry.weight c * exp (-s.separation) *
      (powerPrice s.p.ε 4 / s.output^2) := by
  let h := s.other u v
  obtain ⟨t⟩ := (s.otherCarry u v).has_rows
  have a := h.covariance_rated
  rw [h.cross_eq] at a
  refine ⟨a,?_⟩
  have q : ‖h.value‖ ≤ h.weight * exp (-h.separation) *
      (YMCS.Curvature.Jet.coefficient 4 / h.p.ε * h.ε)^4 := t.pair_value
  have e : h.value = h.covariance 1 := by rw [value,Continuation.exp_zero]; rfl
  rw [e,h.cross_eq,show (4:ℕ) = 2*2 by decide,h.order_cost 2] at q
  exact q

lemma real_bill (u : s.TestField 0 f b) (v : s.TestField 1 g c)
    (a : s.noPhase f) (d : s.noPhase g) :
    Rated s.p s.home (oddPart (s.cross f g))
      (Carry.weight b * Carry.weight c * (exp (3*s.p.s₂.r) * (exp (-s.separation) *
        (powerPrice s.p.ε 4 / s.output^2)))) ∧
    |(s.cross f g 1).im| ≤ Carry.weight b * Carry.weight c * exp (-s.separation) *
      (powerPrice s.p.ε 6 / s.output^3) := by
  let h := s.other u v
  obtain ⟨t⟩ := (s.otherCarry u v).has_rows
  have re : ∀ i U V, (h.φ i U).im = (h.φ i V).im := by
    intro i
    fin_cases i
    · exact a
    exact d
  have q := t.imaginary_tail re
  have w := t.pair_imag re
  have e : h.value = h.covariance 1 := by rw [value,Continuation.exp_zero]; rfl
  change Rated h.p h.home (oddPart h.covariance) (h.weight * (exp (3*h.p.s₂.r) *
    (exp (-h.separation) * (YMCS.Curvature.Jet.coefficient 4 / h.p.ε * h.ε)^4))) at q
  rw [h.cross_eq,show (4:ℕ) = 2*2 by decide,h.order_cost 2] at q
  rw [e,h.cross_eq,show (6:ℕ) = 2*3 by decide,h.order_cost 3] at w
  exact ⟨q,w⟩

#print axioms shift_bill
#print axioms cross_bill
#print axioms real_bill
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
