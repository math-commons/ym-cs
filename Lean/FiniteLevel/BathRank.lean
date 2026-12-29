import BathCut
/-!
# Pass the integrated cut energy and Poisson residual to a prescribed rank ceiling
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

def pays (l n m j : ℕ) (b : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : TopologicalSpace J)
    (_ : DiscreteTopology J) (_ : MeasurableSpace J) (_ : BorelSpace J) (_ : Nonempty J)
    (F : AllMat (Row (spatial n m j)) → Mat J) (h : Amplifies (fun z => z^l) F)
    (d : ℕ) (S : Fin d → Set (Plane.Edge (spatial n m j))) (spin : Fin d → Bool)
    (w : Cut n m j J → ℝ) (cw : Continuous w) (p : ∀ x, 0 < w x)
    (γ : ℝ) (G : Cut n m j J × Cut n m j J → Cut n m j J → ℂ),
    0 < γ ∧ Continuous (Function.uncurry G) ∧
      work n m j h S spin w cw p γ G < (1-b) * CapSignal.part (regularGrid m) l n 1 j ^ 2

theorem pays.variance (q : pays l n m j b) : lowVariance l n m j b := by
  obtain ⟨J,f,k,t,d,o,y,a,F,h,u,S,s,w,cw,p,γ,G,hγ,cg,v⟩ := q
  exact ⟨J,f,k,t,d,o,y,F,h,w,cw,p,(on_cut n m j h S s cw p hγ cg).trans_lt v⟩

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

#print axioms pays.variance
#print axioms tests.rank
#print axioms tests.variance
#print axioms tests.plane
#print axioms tests.gap

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
