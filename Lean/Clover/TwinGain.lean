import TwinStages
/-!
# One deterministic replacement per observed scale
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

def before (m : ℕ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) (j : ℕ) :=
  cost m (project l M j) (stage l k n β M j)

def after (m : ℕ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) (j : ℕ) :=
  cost m (predicted l (project l M j)) (stage l k n β M (j+1))

def gain (m : ℕ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) (j : ℕ) :=
  after m l k n β M j - before m l k n β M (j+1)

lemma step (m : ℕ) (l : ℕ+) (k : ℤ) (β : ℝ) (M : Shape) (h : j < n) :
    before m l k n β M j ≤ after m l k n β M j := by
  rw [before,next l k β M h]
  exact contraction (project_ok l M j).1 (project_carries l M j) _ _ _

lemma bound (d : EvenBox M) (m : ℕ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) :
    before m l k n β M n ≤ ‖(RegularCover.observed l 1 k n β M).trace‖^2 := by
  rw [← same_trace l k β M (le_refl n),before,first]
  exact initial (project_ok _ _ _) d _ _ _

lemma output (m : ℕ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :
    before m l k n β M 0 = (pairing m (RegularCover.observed l 1 k n β M)).re := by
  rw [before,last,pairing_eq,Complex.ofReal_re]
  rfl

#print axioms step
#print axioms bound

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
