import SingleRatio
/-!
# An explicit single-square thermal test at every finite rank
The threshold is conservative and polynomial in inverse rank. The
interacting three-time estimate and the excitation signal remain external.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open SingleCut

namespace SingleCut
set_option exponentiation.threshold 2048 in
theorem polynomial (r : ℕ) : window r = 1/(2^1889*((r:ℝ)+1)^182) := by
  unfold window allowance
  rw [p_cast,n_cast,q_cast]
  generalize (r:ℝ)+1 = z
  ring

theorem test_fit {B : Schedule} {l j r : ℕ} (h : Test (B.logs l j) r)
    (a : Ready (B.count j) r) : Fit (B.four.logs l j) r := by
  obtain ⟨_,p,z,v⟩ := h.matched
  exact window_fit p z a v

end SingleCut

namespace Schedule
variable {B : Schedule} {l r : ℕ} {c : Free.Span}

def SquareTest (B : Schedule) (l r : ℕ) :=
  ∃ᶠ j in atTop, SingleCut.Test (B.logs l j) r

theorem SquareTest.boxes (h : B.SquareTest l r) : B.four.Boxes l r :=
  (h.and_eventually (ready B r)).mono fun _ w => test_fit w.1 w.2

theorem SquareTest.scalar (h : B.SquareTest l r) (p : 0 < r) :
    ThermalBound.Scalar l r := h.boxes.scalar p

theorem SquareTest.plane (h : B.SquareTest l r) (p : 0 < r) :
    Constructed l := h.boxes.plane p

theorem SquareTest.gap (h : B.SquareTest l r) (p : 0 < r) (v : Ratio01 l c) :
    GapAt l r := h.boxes.gap p v

theorem SquareTest.short (h : B.SquareTest l r) (p : 0 < r) (v : Short01 l c) :
    GapAt l r := h.boxes.short p v

end Schedule

#print axioms SingleCut.polynomial
#print axioms SingleCut.test_fit
#print axioms Schedule.SquareTest.boxes
#print axioms Schedule.SquareTest.scalar
#print axioms Schedule.SquareTest.plane
#print axioms Schedule.SquareTest.gap
#print axioms Schedule.SquareTest.short

end FiveBox
end YMCS.Marked.FiniteLevel
