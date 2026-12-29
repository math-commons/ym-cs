import WallSquare
/-!
# One spatial space on dyadic boxes at every integer time multiple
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

def spatial (n m j : ℕ) := (regularGrid m).lattice (panel n 1) j
def halfIndex (m j : ℕ) := 2 * (m+1) * 2^j - 1
def twice (d : ℕ) := d+d+1
def coefficient (m j : ℕ) := (regularGrid m).coupling j
def radius (m j : ℕ) := radiusAt 8 (coefficient m j)

lemma first_count : (spatial n m j 2).val = twice (halfIndex m j) + 1 := by
  change ((regularGrid m).side j 1).val = _
  rw [Schedule.side_exact _ _ one_pos,one_mul]
  have p : 0 < 2 * (m+1) * 2^j := by positivity
  change 4 * (m+1) * 2^j = _
  unfold twice halfIndex
  rw [show 4*(m+1)*2^j = 2*(2*(m+1)*2^j) by ring]
  omega

lemma second_count :
    ((regularGrid m).lattice (panel n 2) j 2).val = twice (twice (halfIndex m j)) + 1 := by
  change ((regularGrid m).side j 2).val = _
  rw [Schedule.side_exact _ _ two_pos]
  have h := first_count n m j
  change ((regularGrid m).side j 1).val = _ at h
  rw [Schedule.side_exact _ _ one_pos,one_mul] at h
  rw [h]
  unfold twice
  omega

variable [DecidableEq J] {l : ℕ} {F : AllMat (Row (spatial n m j)) → Mat J}
  (h : Amplifies (fun z => z^l) F)

def single := thermal (N:=spatial n m j) h (coefficient m j) (radius m j)

theorem same_step :
    thermal (N:=(regularGrid m).lattice (panel n 2) j) h (coefficient m j) (radius m j) =
      single n m j h := by
  rfl

def half := (single n m j h).iterate (sides (spatial n m j)) (halfIndex m j)

theorem half_symm : (half n m j h).adj = half n m j h :=
  Kernel.iterate_symm _ (reverse_thermal h _ _) _

#print axioms first_count
#print axioms second_count
#print axioms same_step
#print axioms half_symm

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
