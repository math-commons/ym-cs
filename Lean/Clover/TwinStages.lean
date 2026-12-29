import TwinContraction
/-!
# The true prefix followed by a straight projection to the fixed observation torus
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
variable {j : ℕ}

def level (l : ℕ+) (β : ℝ) (j : ℕ) := (l.val:ℝ)^j*β

def stage (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) (j : ℕ) :=
  RegularCover.observed l 1 k (n-j) (level l β j) (Thermal.grid l M j)

lemma last (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :
    stage l k n β M 0 = RegularCover.observed l 1 k n β M := by
  simp only [stage,level,Nat.sub_zero,pow_zero,one_mul]
  rfl

lemma first (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :
    stage l k n β M n = Laws.start (Thermal.grid l M n) (level l β n) k := by
  rw [stage,Nat.sub_self]
  rfl

abbrev rate_nn (l : ℕ+) (β : ℝ) (j : ℕ) :=
  (show 0 ≤ max (level l β j/1) 0 from le_max_right _ _)

lemma next (l : ℕ+) (k : ℤ) (β : ℝ) (M : Shape) (h : j < n) :
    stage l k n β M j = (stage l k n β M (j+1)).out
      (Comparison.Cut.whole l (Thermal.grid l M j)) (rate_nn l β j) := by
  have s : level l β (j+1) = l.val * level l β j := by
    simp only [level,pow_succ]
    ring
  rw [stage,stage,show n-j=n-(j+1)+1 by omega,s,RegularCover.observed]
  rfl

lemma same_trace (l : ℕ+) (k : ℤ) (β : ℝ) (M : Shape) (h : j ≤ n) :
    (stage l k n β M j).trace = (RegularCover.observed l 1 k n β M).trace := by
  induction j with
  | zero => rw [last]; rfl
  | succ j ih =>
    have t := ih (by omega)
    rw [next l k β M (show j < n by omega),trace_step] at t
    exact t

#print axioms same_trace

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
