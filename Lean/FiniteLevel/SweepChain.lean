import SweepTrim
/-!
# Any finite number of alternating conditional averages with a one-sided tail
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
def Covers := ∀ t : X × X, ∀ z, (B.move () ((C.move () t).1,z)).1 = (B.move () (t.2,z)).1

omit [T2Space X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
    [IsFiniteMeasure ν] in
lemma reads_after (k : Covers B C) :
    Reads C (avg B ν w f) := by
  intro t
  simp only [avg,Blocks.conditionalMean,Blocks.normAt,k t]

def finalCost (ν : Measure X) (w : X → ℝ) (r : ℝ) (f : X → ℂ) :=
  ((1+r) * loss B ν w f + remainder B ν w f r) / 2

def bill (B C : Blocks Unit X) (ν : Measure X) (w : X → ℝ) (r : ℝ) :
    ℕ → (X → ℂ) → ℝ
  | 0, f => loss B ν w f + finalCost C ν w r (avg B ν w f)
  | n+1, f => loss B ν w f + bill C B ν w r n (avg B ν w f)

variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

theorem bound (a : Valid B ν) (b : Valid C ν) (k : Covers B C) (l : Covers C B)
    (cf : Continuous f) (r : ℝ) (n : ℕ) :
    spread ν w f ≤ bill B C ν w r n f := by
  induction n generalizing B C f with
  | zero =>
    rw [drop B cw p z a cf,bill]
    exact add_le_add_right (local_bound C cw p z b (smooth B cw p z cf)
      (reads_after B C k) r) _
  | succ n ih =>
    rw [drop B cw p z a cf,bill]
    exact add_le_add_right (ih C B b a l k (smooth B cw p z cf)) _

end Sweep

#print axioms Sweep.reads_after
#print axioms Sweep.bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
