import LevelGroupProject
/-!
# Real and phase bounds at the same coefficient price
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape}
  {V : Words (Free l M) α} {c : α → ℂ}
theorem Paid.real (h : Paid V c (ε*r^2)) (he : 0 ≤ ε) (hr : 0 < r) :
    Source.Represents ε r (fun x => ((read V c (point r x)).re : ℂ)) :=
  h.component (Complex.ofRealCLM.comp Complex.reCLM)
    (fun z => by simpa using Complex.abs_re_le_norm z) he hr

theorem Paid.imag (h : Paid V c (ε*r^2)) (he : 0 ≤ ε) (hr : 0 < r) :
    Source.Represents ε r (fun x => ((read V c (point r x)).im : ℂ)) :=
  h.component (Complex.ofRealCLM.comp Complex.imCLM)
    (fun z => by simpa using Complex.abs_im_le_norm z) he hr

#print axioms Paid.real
#print axioms Paid.imag

end Group

end YMCS.Level.PureGuard
