import PinWitness
/-!
# An exact rank finiteness test by one pinned return on each selected mesh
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

variable {l r : ℕ} {b : ℝ}

def frequentWalls (l : ℕ) (b : ℝ) :=
  ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop, wins l n m j b

def anchored (l : ℕ) := ∃ b : ℝ, 0 < b ∧ frequentWalls l b

def flatWall (l : ℕ) :=
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop,
    b * CapSignal.part (regularGrid m) l n 1 j * shortWall n m j l 1 < longWall n m j l 1

theorem flatWall.anchored (h : flatWall l) : anchored l := by
  obtain ⟨b,p,v⟩ := h
  refine ⟨b,p,v.mono ?_⟩
  rintro n ⟨m,y⟩
  exact ⟨m,y.mono fun _ u => ⟨1,u⟩⟩

theorem frequentWalls.pass {C : ℝ} (v : frequentWalls l b) (p : 0 < b) (q : 1 ≤ C*b^2) :
    ∃ᶠ n in atTop, passes l n C := by
  apply v.mono
  rintro n ⟨m,y⟩
  exact ⟨m,y.mono fun j u => win_bound n m j l p q u⟩

theorem frequentWalls.rank (v : frequentWalls l b) (p : 0 < b) (o : 0 < r)
    (q : 1 ≤ ((r:ℝ)+1/2)*b^2) : ThermalBound.Scalar l r :=
  (unbounded_iff o (show (r:ℝ) < r+1/2 by linarith) (by linarith)).mp (v.pass p q)

theorem anchored_iff : anchored l ↔ CapSignal.bounded l := by
  constructor
  · rintro ⟨b,p,v⟩
    refine ⟨1/b^2,v.pass p ?_⟩
    rw [div_mul_cancel₀ _ (by positivity)]
  rintro ⟨C,t⟩
  refine ⟨1/(|C|+1),by positivity,t.mono ?_⟩
  rintro n ⟨m,y⟩
  refine ⟨m,(y.and_eventually (part_positive _ (grid_even m) l n 2)).mono ?_⟩
  exact fun j u => bound_win n m j l u.1 u.2

theorem finite_iff : anchored l ↔ ∃ r, ThermalBound.Scalar l r :=
  anchored_iff.trans bounded_iff

theorem anchored.plane (h : anchored l) : InfiniteBox.Constructed l :=
  (anchored_iff.mp h).plane

open InfiniteBox.FiniteRead.Fusion
theorem anchored.gap {c : Free.Span} (h : anchored l) (s : Signal l c) : ∃ r, GapAt l r :=
  (anchored_iff.mp h).gap s

theorem flat_gap {c : Free.Span} (h : flatWall l) (s : Signal l c) : ∃ r, GapAt l r :=
  h.anchored.gap s

#print axioms flatWall.anchored
#print axioms frequentWalls.pass
#print axioms frequentWalls.rank
#print axioms anchored_iff
#print axioms finite_iff
#print axioms anchored.plane
#print axioms anchored.gap
#print axioms flat_gap

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
