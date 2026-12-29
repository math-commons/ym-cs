import TwinJensen
/-!
# Independent heat noise can only decrease the projected energy
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

theorem contraction (p : Continuous T) (q : Carries T) (J : Laws (Cells.fine l M))
    (hβ : 0 ≤ β) (n : ℕ) :
    cost n T (J.out (Comparison.Cut.whole l M) hβ) ≤ cost n (predicted l T) J := by
  let f := fun (b : Tag N n) Z => coeff (moved l T Z) J b
  have a (b : Tag N n) : Integrable (f b) (noise M β) :=
    (joint_moved p.measurable J b β).integral_prod_right
  have h (Z : Field M) : ∑ b, ‖f b Z‖^2 ≤ cost n (predicted l T) J :=
    (rotate (measurable_p p.measurable l) J (T Z) n).le
  simp only [cost,mixture p q]
  exact contract f a h

lemma trace_step (J : Laws (Cells.fine l M)) (hβ : 0 ≤ β) :
    (J.out (Comparison.Cut.whole l M) hβ).trace = J.trace :=
  Comparison.Cut.exact hβ J.ia

#print axioms contraction
#print axioms trace_step

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
