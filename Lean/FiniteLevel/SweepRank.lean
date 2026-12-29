import SweepCut
/-!
# A finite sequence of block averages suffices for a prescribed thermal ceiling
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

namespace Sweep
variable {l r : ℕ} {b : ℝ}

def pays (l n m j : ℕ) (b : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : TopologicalSpace J)
    (_ : DiscreteTopology J) (_ : MeasurableSpace J) (_ : BorelSpace J) (_ : Nonempty J)
    (F : AllMat (Row (spatial n m j)) → Mat J) (h : Amplifies (fun z => z^l) F)
    (S : Set (Plane.Edge (spatial n m j))) (spin : Bool)
    (w : Cut n m j J → ℝ) (_ : Continuous w) (_ : ∀ x, 0 < w x)
    (R : ℝ) (t : ℕ), budget n m j h S spin w R t < (1-b) * CapSignal.part (regularGrid m) l n 1 j ^ 2

theorem pays.variance (q : pays l n m j b) : lowVariance l n m j b := by
  obtain ⟨J,f,k,t,d,o,y,a,F,h,S,s,w,cw,p,R,t₁,v⟩ := q
  exact ⟨J,f,k,t,d,o,y,F,h,w,cw,p,(Sweep.variance n m j h S s cw p R t₁).trans_lt v⟩

def tests (l : ℕ) (b : ℝ) :=
  ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop, pays l n m j b

theorem tests.rank (t : tests l b) (o : 0 < r) (p : 1/((r:ℝ)+1) < b) :
    ThermalBound.Scalar l r := by
  apply (sharp_wall o).mp
  refine ⟨b,p,t.mono ?_⟩
  rintro n ⟨m,u⟩
  refine ⟨m,u.mono ?_⟩
  intro j v
  exact find_win n m j l ((low_iff n m j).mp v.variance)

theorem tests.variance (t : tests l b) (p : 0 < b) : slack l := by
  refine ⟨b,p,t.mono ?_⟩
  rintro n ⟨m,u⟩
  exact ⟨m,u.mono fun _ v => v.variance⟩

theorem tests.plane (t : tests l b) (p : 0 < b) : InfiniteBox.Constructed l :=
  (t.variance p).plane

open InfiniteBox.FiniteRead.Fusion
theorem tests.gap {c : Free.Span} (t : tests l b) (p : 0 < b)
    (z : Signal l c) : ∃ r, GapAt l r := (t.variance p).gap z



end Sweep

#print axioms Sweep.pays.variance
#print axioms Sweep.tests.rank
#print axioms Sweep.tests.variance
#print axioms Sweep.tests.plane
#print axioms Sweep.tests.gap

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
