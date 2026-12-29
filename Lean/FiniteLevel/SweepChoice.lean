import SweepContract
/-!
# Use the smaller available error bound at the final conditional refresh
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Sweep
open Jump Jump.Exchange Variance
variable (B C : Blocks Unit X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ} {f g : X → ℂ}
def last (ν : Measure X) (w : X → ℝ) (r : ℝ) (f : X → ℂ) :=
  let u := ((1+r) * loss B ν w f + adjusted B ν w r f) / 2
  if chi B ν w < 1 then min u (loss B ν w f / (1-chi B ν w)) else u

def charge (B C : Blocks Unit X) (ν : Measure X) (w : X → ℝ) (r : ℝ) :
    ℕ → (X → ℂ) → ℝ
  | 0, f => loss B ν w f + last C ν w r (avg B ν w f)
  | n+1, f => loss B ν w f + charge C B ν w r n (avg B ν w f)

variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

theorem last_bound (a : Valid B ν) (cf : Continuous f) (d : Reads B f) (r : ℝ) :
    spread ν w f ≤ last B ν w r f := by
  have q := refined B cw p z a cf d r
  simp only [last]
  split
  · exact le_min q (poincare B cw p z a cf d ‹_›)
  exact q

theorem charge_bound (a : Valid B ν) (b : Valid C ν) (k : Covers B C) (l : Covers C B)
    (cf : Continuous f) (r : ℝ) (n : ℕ) :
    spread ν w f ≤ charge B C ν w r n f := by
  induction n generalizing B C f with
  | zero =>
    rw [drop B cw p z a cf,charge]
    exact add_le_add_right (last_bound C cw p z b (smooth B cw p z cf)
      (reads_after B C k) r) _
  | succ n ih =>
    rw [drop B cw p z a cf,charge]
    exact add_le_add_right (ih C B b a l k (smooth B cw p z cf)) _

end Sweep

#print axioms Sweep.last_bound
#print axioms Sweep.charge_bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
