import ParityPhaseArg
/-!
# Wilson determinant measurements of the two phase inputs

The first two grades feeding the Gaussian response are measured
using the displaced configurations at X, -X and 0.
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

def measuredOdd (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  (observed s T X - observed s T (-X))/2

def measuredEven (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  (observed s T X + observed s T (-X))/2

theorem determinant_grades (bare : s.laws = Laws.start _ s.β 1)
    (Y : Free s.l s.M ⊕ Fin 2 → Colour.Triple) (e : ∀ i, Y (.inl i) = X i)
    (h : pulse S X) (small : S.card ≤ 1048576) :
    |measuredOdd s T X - (actualGrade v Y 1).im| ≤ remainder v.P S 3 ∧
    |measuredEven s T X - (actualGrade v Y 2).im| ≤ remainder v.P S 4 := by
  obtain ⟨a,b⟩ := grade_bound v X Y e h
  rw [measuredOdd,measuredEven,observed_eq v T X bare h small,
    observed_eq v T (-X) bare (pulse.neg X h) small]
  constructor
  · simpa [oddAverage] using (Complex.abs_im_le_norm _).trans a
  simpa [evenAverage] using (Complex.abs_im_le_norm _).trans b

#print axioms determinant_grades
end YMCS.Torus.ParityClover.Bare
end
