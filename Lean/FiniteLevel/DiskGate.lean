import DiskAspect
/-!
# A single prescribed geometry for each rank and the clover implications
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
variable {l : ℕ} {c : Free.Span}

def test (l r : ℕ) := passes l (index r) (testPrice r)
def wallTest (l r : ℕ) := pinned l r (index r)

theorem test_iff (o : 0 < r) : test l r ↔ ThermalBound.Scalar l r :=
  selected o le_rfl
theorem wall_iff (o : 0 < r) : wallTest l r ↔ ThermalBound.Scalar l r :=
  selected_wall o le_rfl

theorem barrier (o : 0 < r) (h : index r ≤ n) (u : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ¬ pairBound l n m j (testPrice r) ∧
      ¬ Wall.wins l n m j (1/testPrice r) := by
  apply Eventually.and
  · exact not_frequently.mp fun g => u ((selected o h).mp ⟨m,g⟩)
  exact not_frequently.mp fun g => u ((selected_wall o h).mp ⟨m,g⟩)

theorem plane (o : 0 < r) (u : test l r ∨ wallTest l r) : Constructed l :=
  construct (u.elim (test_iff o).mp (wall_iff o).mp)

theorem gap (o : 0 < r) (u : test l r ∨ wallTest l r) (v : LocalPair.signal l c m) :
    GapAt l r := v.gap (u.elim (test_iff o).mp (wall_iff o).mp)

theorem level (o : 0 < l) (u : test l (2*l) ∨ wallTest l (2*l))
    (v : LocalPair.signal l c 2) : GapAt l (2*l) :=
  gap (by positivity) u v

#print axioms test_iff
#print axioms wall_iff
#print axioms barrier
#print axioms plane
#print axioms gap
#print axioms level

end YMCS.Marked.FiniteLevel.ThinDisk
