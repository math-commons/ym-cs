import ParityWilsonRead
/-!
# The odd measurement vanishes for a one-colour pulse

Gauge invariance applies to the displaced links themselves at zero
retained field. The error for grade one on such a ray is cubic.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)

open Torus.WilsonLoop.Marked.Ball
open YMCS.Triple

theorem flip (g : SU) (e : act g X = -X) :
    detAt s T (-X) = detAt s T X := by
  rw [detAt,detAt,← e,Torus.WilsonLoop.Marked.Ball.moved s.move T g X]
  simpa [determinant] using determinant_rotated (fun _ => g) (Comparison.displaced T s.ε X) 1

theorem impulse_zero (u : Slot s.l s.M) (r : ℝ) :
    measuredOdd s T (impulse u r) = 0 := by
  obtain ⟨g,h⟩ := impulse_flip u
  simp only [measuredOdd,observed,measured,flip T _ g (h r),sub_self,zero_div]

include T in
theorem flip_bound (bare : s.laws = Laws.start _ s.β 1)
    (Y : Free s.l s.M ⊕ Fin 2 → Colour.Triple) (e : ∀ i, Y (.inl i) = X i)
    (h : Sparse.pulse S X) (small : S.card ≤ 1048576) (g : SU) (f : act g X = -X) :
    |(actualGrade v Y 1).im| ≤ Sparse.remainder v.P S 3 := by
  have u := (determinant_grades v T X bare Y e h small).1
  simpa only [measuredOdd,observed,measured,flip T X g f,sub_self,zero_div,zero_sub,abs_neg] using u

#print axioms flip_bound
end YMCS.Torus.ParityClover.Bare
end
