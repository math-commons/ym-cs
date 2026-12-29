import PinWilson
/-!
# The same fixed links in the short and long time boxes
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

def shortWall (l : ℕ) (x : Links (spatial n m j)) :=
  (fixed (first_count n m j) l (coefficient m j) (radius m j) x).re

def longWall (l : ℕ) (x : Links (spatial n m j)) :=
  (fixed (second_count n m j) l (coefficient m j) (radius m j) x).re

variable (x : Links (spatial n m j))

include h in
theorem short_diag :
    shortWall n m j l x = (half n m j h).diagonal (sides (spatial n m j)) x := by
  rw [shortWall,pinned_diagonal h,Complex.ofReal_re]
  rfl

include h in
theorem long_diag :
    longWall n m j l x =
      ((half n m j h).square (sides (spatial n m j))).diagonal (sides (spatial n m j)) x := by
  rw [longWall,pinned_diagonal (N:=(regularGrid m).lattice (panel n 2) j) h,Complex.ofReal_re]
  change ((thermal h (coefficient m j) (radius m j)).iterate (sides (spatial n m j))
    (twice (halfIndex m j))).diagonal (sides (spatial n m j)) x = _
  rw [twice,Kernel.split,Kernel.square,half_symm]
  rfl

theorem pinned_nonnegative (l : ℕ) :
    0 ≤ shortWall n m j l x ∧ 0 ≤ longWall n m j l x := by
  obtain ⟨I,f,d,b,H,a,_⟩ := unpaired (filled (Row (spatial n m j))) l
  rw [short_diag n m j a,long_diag n m j a]
  exact ⟨Kernel.diag_nn _ _,Kernel.diag_nn _ _⟩

theorem comparison (l : ℕ) :
    (longWall n m j l x)^2 ≤
      (shortWall n m j l x)^2 * CapSignal.part (regularGrid m) l n 2 j := by
  obtain ⟨I,f,d,b,H,a,_⟩ := unpaired (filled (Row (spatial n m j))) l
  rw [short_diag n m j a,long_diag n m j a,second_reading n m j a]
  exact (half n m j a).pinned_le (half_symm n m j a) x

#print axioms short_diag
#print axioms long_diag
#print axioms pinned_nonnegative
#print axioms comparison

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
