import TwinGain
/-!
# Cancellation across scales with no contribution required from the independent noise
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

lemma telescoping {a b : ℕ → ℝ} (n : ℕ) (h : ∀ j < n, a j ≤ b j) :
    a 0 ≤ a n + ∑ j ∈ range n, (b j-a (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [ih fun j p => h j (Nat.lt_succ_of_lt p),h n (Nat.lt_succ_self n)]

theorem total (d : EvenBox M) (m : ℕ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) :
    (pairing m (RegularCover.observed l 1 k n β M)).re ≤
      ‖(RegularCover.observed l 1 k n β M).trace‖^2 + ∑ j ∈ range n, gain m l k n β M j := by
  rw [← output]
  refine (telescoping n (a:=before m l k n β M) (b:=after m l k n β M)
     (fun j h => step m l k β M h)).trans ?_
  exact add_le_add (bound d m l k n β) le_rfl

def Budget (m : ℕ) (S : ℝ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :=
  ∑ j ∈ range n, gain m l k n β M j ≤
    (exp (S/4)-1) * ‖(RegularCover.observed l 1 k n β M).trace‖^2

theorem of_budget (d : EvenBox M) (h : Budget m S l k n β M) :
    TestAt m S (RegularCover.observed l 1 k n β M) := by
  unfold Budget at h
  unfold TestAt
  linarith only [total d m l k n β,h]

#print axioms total
#print axioms of_budget

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
