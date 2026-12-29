import WilsonPlaceCovariance
/-!
# Any sequence of admissible square sizes and spatial anchors
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}

open Bridge Time YMCS.Marked
open scoped ComplexOrder
variable {a' : ℕ} {y x v : Plane.Base N}

variable {I : Type} {f : Filter I} {N₁ : I → Shape} {b : I → ℝ} {a₁ : I → ℕ}


lemma placed_mean (x : Plane.Base N) (a : ℕ) :
    shapeMean β k (atPlace x a).toContour = shapeMean β k (boxSquare N a).toContour := by
  simpa only [zero_add,place_origin] using at_mean (β:=β) (k:=k) 0 x a

theorem OpenData.placed (u : OpenData N₁ b k (fun i => boxSquare _ (a₁ i)) θ f)
    (v : ∀ i, Plane.Base (N₁ i)) :
    OpenData N₁ b k (fun i => atPlace (v i) (a₁ i)) θ f := by
  refine ⟨⟨u.prices.grows,?_⟩,?_⟩
  · filter_upwards [u.legal,u.prices.cool] with i g r
    have z : curve N₁ b k (fun j => atPlace (v j) (a₁ j)) i =
        curve N₁ b k (fun j => boxSquare _ (a₁ j)) i :=
      funext (fun _ => normAt_placed g.1 g.2.1 _ _)
    rw [z]
    exact r
  filter_upwards [u.legal] with i g
  exact ⟨g.1,g.2.1,(placed_mean _ _).trans_ne g.2.2⟩

theorem Setup.placed (u : Setup l M h β k t θ)
    (a : ℕ → ℕ) (v : ∀ i, Plane.Base (lattice l M i))
    (p : ∀ᶠ i in atTop, 0 < a i ∧ sideRatio l h i (a i) ≤ t) :
    OpenData (lattice l M) (levelβ l β) k (fun i => atPlace (v i) (a i)) θ atTop := by
  refine OpenData.placed (a₁:=a) ?_ v
  have e (n : ℕ) := even_finer u.even n l
  have y (n : ℕ) := levelβ_ge u.large n l
  refine ⟨⟨span_grows u.scale M,?_⟩,?_⟩
  · filter_upwards [u.exposed,p] with i g w
    exact cool_of_lag (e i) (y i) u.power (g _ w.1 w.2)
  filter_upwards [u.exposed,p] with i g w
  exact ⟨e i,y i,(g _ w.1 w.2).1⟩

#print axioms placed_mean
#print axioms OpenData.placed
#print axioms Setup.placed
end YMCS.Torus.WilsonLoop.Profile
