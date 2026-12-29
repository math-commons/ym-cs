import CapReadings
/-!
# Three admissible partition functions suffice for the fixed-level thermal input
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open ConvexMesh SingleCut
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight

namespace Schedule
variable {B : Schedule} {l r : ℕ} {c : Free.Span}

def AdmissibleTest (B : Schedule) (l r : ℕ) :=
  Even B.H ∧ ∃ A E : ℝ, A < log ((r:ℝ)+1/8) ∧ E < cellBudget r ∧
    ∃ᶠ j in atTop, multiplicityLog (B.regularLogs l j) ≤ A ∧
      timeLoss (B.regularLogs l j) 4 4 ≤ E

theorem AdmissibleTest.square (h : B.AdmissibleTest l r) : B.SquareTest l r := by
  obtain ⟨a,A,E,p,q,w⟩ := h
  have m := pass_upper (B.multiplicity_limit a l) p
  have n := pass_upper (B.drop_limit a l) q
  apply dyadic_square
  apply (w.and_eventually (m.and n)).mono
  intro i v
  obtain ⟨⟨b,d⟩,x,y⟩ := v
  refine ⟨?_,y d⟩
  exact (Real.exp_le_exp.mpr (x b)).trans_eq (Real.exp_log (by positivity))

theorem AdmissibleTest.boxes (h : B.AdmissibleTest l r) : B.four.Boxes l r :=
  h.square.boxes

theorem AdmissibleTest.scalar (h : B.AdmissibleTest l r) (p : 0 < r) :
    ThermalBound.Scalar l r := h.square.scalar p

theorem AdmissibleTest.plane (h : B.AdmissibleTest l r) (p : 0 < r) :
    Constructed l := h.square.plane p

theorem AdmissibleTest.gap (h : B.AdmissibleTest l r) (p : 0 < r) (v : Ratio01 l c) :
    GapAt l r := h.square.gap p v

theorem AdmissibleTest.short (h : B.AdmissibleTest l r) (p : 0 < r) (v : Short01 l c) :
    GapAt l r := h.square.short p v
end Schedule

#print axioms Schedule.AdmissibleTest.square
#print axioms Schedule.AdmissibleTest.boxes
#print axioms Schedule.AdmissibleTest.scalar
#print axioms Schedule.AdmissibleTest.plane
#print axioms Schedule.AdmissibleTest.gap
#print axioms Schedule.AdmissibleTest.short

end FiveBox
end YMCS.Marked.FiniteLevel
