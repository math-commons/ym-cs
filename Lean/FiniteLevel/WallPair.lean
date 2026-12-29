import WallBox
/-!
# The two actual thermal readings are the mass and the squared overlap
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

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable [DecidableEq J] {l : ℕ} {F : AllMat (Row (spatial n m j)) → Mat J}
  (h : Amplifies (fun z => z^l) F)

def overlap (K : Kernel X J) [MeasurableSpace X] [CompactSpace X] [T2Space X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] :=
  (K.adj.join K μ).mass μ

theorem first_reading :
    CapSignal.part (regularGrid m) l n 1 j = (half n m j h).mass (sides (spatial n m j)) := by
  change (SiteCut.capped (spatial n m j) (coefficient m j) l (SiteCut.ramp (radius m j))).re = _
  rw [exact_trace h _ _ (first_count n m j)]
  rw [twice,Kernel.even_mass _ (reverse_thermal h _ _),Complex.ofReal_re]
  rfl

theorem second_reading :
    CapSignal.part (regularGrid m) l n 2 j = overlap (half n m j h) (sides (spatial n m j)) := by
  unfold CapSignal.part
  rw [exact_trace (N:=(regularGrid m).lattice (panel n 2) j) h _ _ (second_count n m j)]
  change (((thermal h (coefficient m j) (radius m j)).iterate (sides (spatial n m j))
    (twice (twice (halfIndex m j)))).loop (sides (spatial n m j))).re = _
  simp only [twice]
  rw [Kernel.even_mass _ (reverse_thermal h _ _),Complex.ofReal_re,Kernel.split,overlap,half_symm]
  rfl

theorem bound_iff (C : ℝ) :
    pairBound l n m j C ↔
      (half n m j h).mass (sides (spatial n m j)) ^ 2 ≤
        C * overlap (half n m j h) (sides (spatial n m j)) := by
  rw [pairBound,first_reading n m j h,second_reading n m j h]

theorem signed_nonnegative (l : ℕ) :
    0 ≤ CapSignal.part (regularGrid m) l n 1 j ∧ 0 ≤ CapSignal.part (regularGrid m) l n 2 j := by
  obtain ⟨I,f,d,b,H,a,_⟩ := unpaired (filled (Row (spatial n m j))) l
  rw [first_reading n m j a,second_reading n m j a]
  exact ⟨Kernel.mass_nn _,Kernel.mass_nn _⟩

#print axioms first_reading
#print axioms second_reading
#print axioms bound_iff
#print axioms signed_nonnegative

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
