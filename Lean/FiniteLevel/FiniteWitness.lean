import RationalWilson
import MixedReading
import TerminalTargets
/-!
# A single-level route through the signed Wilson meshes
Each theorem is conditional. Wilson changes of cut, numerical estimates
on the five boxes and a local signal must hold at the same fixed level.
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
open ThermalBound (Scalar)

def GapAt (l r : ℕ) :=
  Scalar l r ∧ Constructed l ∧ Survives l ∧ 0 < Mass.gap l ∧ Decay l (Mass.gap l)

namespace Schedule
variable {B : Schedule} {l j r t m x y : ℕ} {U : Modes}

variable {c : Free.Span}

def Identities (B : Schedule) (l j r : ℕ) :=
  ∃ U : Modes, B.Cuts l j U ∧ B.RationalCuts l j r U

def FiveTest (B : Schedule) (l r : ℕ) :=
  ∃ᶠ j in atTop, B.Identities l j r ∧ Fit (B.logs l j) r

def SignedTest (B : Schedule) (l r : ℕ) :=
  ∃ᶠ j in atTop, B.Identities l j r ∧
    ∃ G : Logs, Compared (B.logs l j) G r ∧ Terminal G r

theorem Identities.propagate (h : B.Identities l j r) (v : Fit (B.logs l j) r) :
    B.Propagates l j r := by
  obtain ⟨U,a,d⟩ := h
  exact from_cuts a d v

theorem SignedTest.five (h : B.SignedTest l r) : B.FiveTest l r := by
  apply h.mono
  rintro j ⟨id,G,w,v⟩
  exact ⟨id,fit_compared w v⟩

theorem FiveTest.scalar (h : B.FiveTest l r) (p : 0 < r) : Scalar l r :=
  scalar_of_grid p (h.mono fun _ t => t.1.propagate t.2)

theorem FiveTest.plane (h : B.FiveTest l r) (p : 0 < r) : Constructed l :=
  construct (h.scalar p)

theorem FiveTest.gap (h : B.FiveTest l r) (p : 0 < r) (v : Ratio01 l c) : GapAt l r := by
  have s := h.scalar p
  have a := ratio_signal s v
  exact ⟨s,construct s,a,Mass.gap_pos s a,(Mass.threshold s a).mpr le_rfl⟩

theorem SignedTest.gap (h : B.SignedTest l r) (p : 0 < r) (v : Short01 l c) :
    GapAt l r := h.five.gap p (short_ratio v)

theorem at_twice_level (p : 0 < l) (h : B.SignedTest l (2*l)) (v : Short01 l c) :
    GapAt l (2*l) := h.gap (by positivity) v

theorem one_large (N : ℕ)
    (w : ∃ᶠ l : ℕ in atTop, ∃ B : Schedule, B.SignedTest l (2*l) ∧
      ∃ c : Free.Span, Short01 l c) :
    ∃ l : ℕ, N < l ∧ GapAt l (2*l) := by
  obtain ⟨l,⟨B,h,c,v⟩,p⟩ := (w.and_eventually (eventually_gt_atTop N)).exists
  exact ⟨l,p,at_twice_level (by omega) h v⟩

end Schedule

#print axioms Schedule.Identities.propagate
#print axioms Schedule.SignedTest.five
#print axioms Schedule.FiveTest.scalar
#print axioms Schedule.FiveTest.plane
#print axioms Schedule.FiveTest.gap
#print axioms Schedule.SignedTest.gap
#print axioms Schedule.at_twice_level
#print axioms Schedule.one_large

end FiveBox
end YMCS.Marked.FiniteLevel
