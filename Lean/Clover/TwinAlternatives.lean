import TwinMargin
/-!
# Two sufficient tests on the deterministic predictor at a maximizing scale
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

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


def Increment (m : ℕ) (S : ℝ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :=
  ∀ j, Peak n (before m l k n β M) j →
    gain m l k n β M j ≤ exp (3*S/16) * ‖(RegularCover.observed l 1 k n β M).trace‖^2

lemma allowance (hs : 1024 ≤ S) : exp (S/32)*exp (3*S/16) ≤ exp (S/4)-1 := by
  have p : 2 ≤ exp (S/32) := by linarith only [hs,Real.add_one_le_exp (S/32)]
  have a : 1 ≤ exp (7*S/32) := Real.one_le_exp (by linarith only [hs])
  rw [← Real.exp_add,show S/32+3*S/16=7*S/32 by ring,show S/4=7*S/32+S/32 by ring,Real.exp_add]
  nlinarith only [p,a]

lemma increment {r : ℕ} (hs : 1024 ≤ S) (hr : 0 < r) (hc : penalty M β r ≤ exp (S/32))
    (h : Increment m S l k n β M) :
    PeakTest m S l k n β M := by
  refine ⟨r,hr,fun j v => ?_⟩
  refine (mul_le_mul hc (h j v) ?_ (exp_pos _).le).trans ?_
  · exact sub_nonneg.mpr ((v.2 (j+1) v.1).trans (step _ _ _ _ _ v.1))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (allowance hs) (sq_nonneg _)

#print axioms increment

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
