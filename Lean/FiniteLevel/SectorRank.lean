import SectorBound
/-!
# Rank and plane theorems with a fixed number of conditional sectors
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

variable {l r d : ℕ} {a v : ℝ}

def sectorTest (l r : ℕ) (a v : ℝ) :=
  ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop,
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : TopologicalSpace I)
      (_ : DiscreteTopology I) (_ : MeasurableSpace I) (_ : BorelSpace I)
      (F : AllMat (Row (spatial n m j)) → Mat I) (h : Amplifies (fun z => z^l) F),
      sectors n m j h r a v

theorem sectorTest.pass (t : sectorTest l r a v) (p : 0 < a) (q : 0 < v) :
    ∃ᶠ n in atTop, passes l n (r/(v*a^2)) := by
  apply t.mono
  rintro n ⟨m,y⟩
  refine ⟨m,y.mono ?_⟩
  rintro j ⟨I,f,u,b,o,s,z,F,h,e⟩
  exact sectors_bound n m j h p q e

theorem sectorTest.rank (t : sectorTest l r a v) (p : 0 < a) (q : 0 < v)
    (o : 0 < d) (e : (r:ℝ) < (d+1:ℝ)*(v*a^2)) :
    ThermalBound.Scalar l d := by
  have w : (r:ℝ)/(v*a^2) < d+1 := (div_lt_iff₀ (by positivity)).mpr e
  let C := max ((d:ℝ)+1/2) ((r:ℝ)/(v*a^2))
  have x : (d:ℝ) < C := lt_of_lt_of_le (by linarith : (d:ℝ) < d+1/2) (le_max_left _ _)
  have y : C < d+1 := max_lt (by linarith) w
  exact (unbounded_iff o x y).mp ((t.pass p q).mono fun _ h => h.mono (le_max_right _ _))

theorem sectorTest.plane (t : sectorTest l r a v) (p : 0 < a) (q : 0 < v) :
    InfiniteBox.Constructed l :=
  CapSignal.bounded.plane ⟨_,t.pass p q⟩

open InfiniteBox.FiniteRead.Fusion
theorem sectorTest.gap {c : Free.Span} (t : sectorTest l r a v)
    (p : 0 < a) (q : 0 < v) (z : Signal l c) : ∃ d, GapAt l d :=
  CapSignal.bounded.gap ⟨_,t.pass p q⟩ z

#print axioms sectorTest.pass
#print axioms sectorTest.rank
#print axioms sectorTest.plane
#print axioms sectorTest.gap

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
