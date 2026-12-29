import LocalSlack
/-!
# One-cube signed observations and finite-rank tests at the same fixed level
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open Finset
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut

namespace LocalPair
variable {l n m r : ℕ} {c : Free.Span} {P : Plan m}
def signal (l : ℕ) (c : Free.Span) (m : ℕ) :=
  ∀ n : ℕ, ∃ P : Plan m, Valid P ∧ Free.Fits P c ∧ passes l n c P

theorem signal_iff : signal l c m ↔ unbounded l c m := by
  constructor
  · intro y i
    obtain ⟨A,v,f,h⟩ := y (i+1)
    obtain ⟨H,u⟩ := h.hit v f
    exact ⟨A,H,v,f,u⟩
  intro y i
  obtain ⟨A,H,v,f,h⟩ := y (i+1)
  exact ⟨A,v,f,h.passes v f⟩

theorem signal.active (y : signal l c m) (s : ThermalBound.Scalar l r) : Survives l :=
  (signal_iff.mp y).active s

theorem signal.gap (y : signal l c m) (s : ThermalBound.Scalar l r) : GapAt l r := by
  have a := y.active s
  exact ⟨s,construct s,a,Mass.gap_pos s a,(Mass.threshold s a).mpr le_rfl⟩

theorem signal.from_wall (y : signal l c m) (o : 0 < r) {b : ℝ} (a : 1/((r:ℝ)+1) < b)
    (v : Wall.frequentWalls l b) : GapAt l r :=
  y.gap ((Wall.sharp_wall o).mp ⟨b,a,v⟩)

theorem signal.from_blocks (y : signal l c m) (o : 0 < r) {b : ℝ} (a : 1/((r:ℝ)+1) < b)
    (v : Wall.Sweep.criterion l b) : GapAt l r :=
  y.gap (v.rank o a)

theorem at_one_level (o : 0 < l) {b : ℝ} (a : 1/((↑(2*l:ℕ):ℝ)+1) < b)
    (x : Wall.frequentWalls l b) (y : signal l c 2) : GapAt l (2*l) :=
  y.from_wall (by positivity) a x

#print axioms signal_iff
#print axioms signal.active
#print axioms signal.gap
#print axioms signal.from_wall
#print axioms signal.from_blocks
#print axioms at_one_level

end LocalPair
end FiveBox
end YMCS.Marked.FiniteLevel
